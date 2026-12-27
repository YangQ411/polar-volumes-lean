"""Check this edition's inline Markdown links and statement tables without running Lean."""
import ast
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]


def require(condition, reason):
    if not condition:
        raise SystemExit(reason)


@lru_cache(None)
def text(path):
    return path.read_text(encoding="utf-8")


def anchors(path):
    body = text(path)
    explicit = re.findall(r'<a name="([^"]+)">', body)
    require(len(set(explicit)) == len(explicit), f"Duplicate anchor in {path}")
    headings = re.findall(r"^#+ (.+)$", body, re.M)
    return set(explicit) | {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-")
                            for h in headings}


def check_links(doc):
    count = 0
    for label, target in re.findall(r"\[([^\]\n]*)\]\(([^)\n]+)\)", text(doc)):
        url = urlsplit(target)
        if url.scheme in ("https", "http"):
            continue
        path = (doc.parent / unquote(url.path)).resolve() if url.path else doc
        require(path.is_relative_to(ROOT) and path.exists(), f"{doc}: missing {target}")
        count += 1
        fragment = unquote(url.fragment)
        if not fragment:
            continue
        if path.suffix == ".md":
            require(fragment in anchors(path), f"{doc}: missing anchor {target}")
        elif path.suffix == ".lean":
            lines = text(path).splitlines()
            require(re.fullmatch(r"L[1-9]\d*", fragment) and int(fragment[1:]) <= len(lines),
                    f"{doc}: invalid line {target}")
            if label.startswith(chr(96)) and label.endswith(chr(96)):
                final = label[1:-1].split(".")[-1]
                require(re.search(r"\b" + re.escape(final) + r"\b", lines[int(fragment[1:])-1]),
                        f"{doc}: {label} does not land at {target}")
    return count


def check_tables():
    guide = text(ROOT / "docs/theorem-correspondence.md")
    rows = re.findall(r"^\| \[([^]]+)\]\(#(paper-[^)]+)\) \| (.+?) \| (\d+) \| (\w+) \|$",
                      guide, re.M)
    entries = re.findall(
        r'<a name="(paper-[^"]+)"></a>\n\n### (.+?) · (.+)\n\n'
        r'\*\*(\w+)\*\* · pp?\. (\d+)[\d–-]* · \x60([^\x60]+)\x60', guide)
    require(len(entries) == len({v[-1] for v in entries}) == 42, "Expected 42 labeled statements")
    require(rows == [(label, anchor, title, page, status)
                     for anchor, label, title, status, page, key in entries],
            "The navigation table differs from the statement headings")
    counts = Counter(row[-1] for row in rows)
    require(counts == dict(Full=9, Collective=26, Partial=6, Conventional=1),
            "Unexpected coverage distribution")
    require([(row[0], row[-1]) for row in rows[:4]] ==
            [("Theorem " + c, "Collective") for c in "ABCD"], "Check A–D")
    scope = text(ROOT / "docs/formalization-scope.md")
    for name, number in counts.items():
        require(f"| {name} | {number} |" in scope, f"Check {name} in scope table")
    index = text(ROOT / "docs/declarations.md")
    names = re.findall(r"\[\x60([\w.]+)\x60\]\(\.\./formalization/[\w/]+\.lean#L\d+\)", index)
    require(len(names) == len(set(names)) == 191, "Expected 191 distinct theorem links")


def main():
    library = ROOT / "formalization"
    documents = [*ROOT.glob("*.md"), *(ROOT / "docs").glob("*.md"), library / "README.md"]
    links = sum(check_links(p) for p in documents)
    check_tables()
    modules = list(library.glob("*.lean"))
    for folder in library.iterdir():
        if folder.is_dir() and not folder.name.startswith("."):
            modules.extend(folder.rglob("*.lean"))
    require(len(modules) == 1450, "Check the Lean source set")
    lock = json.loads(text(library / "lake-manifest.json"))["packages"]
    guide = text(ROOT / "docs/reproducibility.md")
    require(len(lock) == 11 and all(p["rev"] in guide for p in lock), "Check dependency pins")
    files = {p.relative_to(ROOT / "manuscript").as_posix()
             for p in (ROOT / "manuscript").rglob("*") if p.is_file() and "__pycache__" not in p.parts}
    require(files == {"scripts/verify.py", "scripts/verify_c.py", "scripts/LICENSE"},
            "Unexpected manuscript directory contents")
    for folder in [ROOT / "scripts", ROOT / "manuscript/scripts"]:
        for p in folder.glob("*.py"):
            ast.parse(text(p), filename=str(p))
    print(f"Checked {links} local links, 42 statements, 191 theorem links and 11 pins.")


if __name__ == "__main__":
    main()
