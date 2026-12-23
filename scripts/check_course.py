#!/usr/bin/env python3
"""Keep the course text honest.

1. Snippets: every ```lean block in course/ must appear, line for line, in a
   compiled Lean file of the same module (NoSorry/MNN.lean, Exercises/MNN*.lean,
   Solutions/MNN.lean). Blocks that are not code (goals, Solidity) use another tag.
2. Evals: every `#eval ...  -- expected` line in NoSorry/ and Solutions/ must
   print what its comment says. The comment may continue after the value with a
   space, comma, colon or semicolon.
3. Links: every relative Markdown link in the repository points at a file that
   exists, and every #anchor matches a heading in the target file (GitHub's
   slug rules).

Run from the repository root after `lake build`:  python scripts/check_course.py
"""
import json
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FENCE = re.compile(r"^```lean[ \t]*\n(.*?)^```", re.S | re.M)


def normalize(text: str) -> str:
    lines = [ln.rstrip() for ln in text.splitlines()]
    return "\n".join(ln for ln in lines if ln.strip())


def module_of(md: Path) -> str | None:
    m = re.match(r"(\d\d[a-z]?)-", md.name)
    return m.group(1) if m else None


def lean_sources(mod: str) -> str:
    files = [ROOT / "NoSorry" / f"M{mod}.lean", ROOT / "Solutions" / f"M{mod}.lean"]
    # M10 also covers M10Capstone, but M01 must not pick up the deep dive M01b
    files += sorted(f for f in (ROOT / "Exercises").glob(f"M{mod}*.lean")
                    if not re.match(r"[a-z]", f.stem[len(mod) + 1:]))
    return "\n".join(normalize(f.read_text(encoding="utf-8")) for f in files if f.exists())


def check_snippets() -> list[str]:
    errors = []
    count = 0
    for md in sorted((ROOT / "course").rglob("*.md")):
        mod = module_of(md)
        blocks = FENCE.findall(md.read_text(encoding="utf-8"))
        if not blocks:
            continue
        if mod is None:
            errors.append(f"{md.relative_to(ROOT)}: has ```lean blocks but no module number")
            continue
        src = lean_sources(mod)
        for i, block in enumerate(blocks, 1):
            count += 1
            if normalize(block) not in src:
                first = normalize(block).splitlines()[0] if normalize(block) else "(empty)"
                errors.append(f"{md.relative_to(ROOT)} block {i} not found in compiled M{mod} files: {first}")
    print(f"snippets checked: {count}")
    return errors


EVAL = re.compile(r"^\s*#eval\b.*?--\s*(.+?)\s*$")


def matches(expected: str, actual: str) -> bool:
    if expected == actual:
        return True
    return expected.startswith(actual) and expected[len(actual)] in " ,:;"


def run_lean(f: Path) -> str:
    out = subprocess.run(["lake", "env", "lean", "--json", f.relative_to(ROOT).as_posix()],
                         cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
    return out.stdout


def check_evals() -> list[str]:
    errors = []
    count = 0
    files = sorted((ROOT / "NoSorry").glob("M*.lean")) + sorted((ROOT / "Solutions").glob("M*.lean"))
    # each file is an independent Lean process; four at a time keeps memory in check
    with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as pool:
        outputs = list(pool.map(run_lean, files))
    for f, stdout in zip(files, outputs):
        rel = f.relative_to(ROOT).as_posix()
        infos = {}
        for line in stdout.splitlines():
            if not line.startswith("{"):
                continue
            msg = json.loads(line)
            if msg.get("severity") == "error":
                errors.append(f"{rel}:{msg['pos']['line']}: {msg['data']}")
            if msg.get("severity") == "information":
                infos.setdefault(msg["pos"]["line"], msg["data"].strip())
        for n, text in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            m = EVAL.match(text)
            if not m:
                continue
            count += 1
            actual = infos.get(n)
            if actual is None:
                errors.append(f"{rel}:{n}: #eval printed nothing")
            elif not matches(m.group(1), actual):
                errors.append(f"{rel}:{n}: comment says `{m.group(1)}`, Lean printed `{actual}`")
    print(f"#eval comments checked: {count}")
    return errors


LINK = re.compile(r"(?<!!)\[[^\]]*\]\(([^)\s]+)\)")
HEADING = re.compile(r"^#{1,6}\s+(.*?)\s*#*\s*$", re.M)
FENCED = re.compile(r"^```.*?^```", re.S | re.M)


def slug(heading: str) -> str:
    text = re.sub(r"`([^`]*)`", r"\1", heading)
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", text)
    text = text.strip().lower()
    text = re.sub(r"[^\w\- ]", "", text)
    return text.replace(" ", "-")


def anchors(md: Path) -> set[str]:
    body = FENCED.sub("", md.read_text(encoding="utf-8"))
    seen: dict[str, int] = {}
    out = set()
    for h in HEADING.findall(body):
        base = slug(h)
        n = seen.get(base, 0)
        seen[base] = n + 1
        out.add(base if n == 0 else f"{base}-{n}")
    return out


def check_links() -> list[str]:
    errors = []
    count = 0
    mds = [p for p in ROOT.rglob("*.md") if ".lake" not in p.parts]
    for md in sorted(mds):
        body = FENCED.sub("", md.read_text(encoding="utf-8"))
        for target in LINK.findall(body):
            if re.match(r"[a-z]+:", target):
                continue
            count += 1
            path, _, frag = target.partition("#")
            dest = (md.parent / path).resolve() if path else md
            rel = md.relative_to(ROOT).as_posix()
            if not dest.exists():
                errors.append(f"{rel}: broken link {target}")
            elif frag and dest.suffix == ".md" and frag not in anchors(dest):
                errors.append(f"{rel}: no heading for #{frag} in {dest.name}")
    print(f"relative links checked: {count}")
    return errors


def main() -> int:
    errors = check_snippets() + check_links()
    if "--no-evals" not in sys.argv:
        errors += check_evals()
    for e in errors:
        print("FAIL", e)
    if errors:
        return 1
    print("course check passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
