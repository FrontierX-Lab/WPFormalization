"""Find v5 results by paper number, target ID or Lean declaration name."""

import argparse
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def load(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("query", help="e.g. 1.1, U.4, v5:thm:intro-absolute, or joint_fixed_genus")
    q = parser.parse_args().query.strip().casefold()
    if not q:
        parser.error("Enter a paper number, target ID or name.")
    targets = load("audit/targets.json")["targets"]
    matches = [t for t in targets if q in (t["id"].casefold(), (t["number"] or "").casefold())]
    if not matches:
        matches = [t for t in targets if any(q in s.casefold() for s in
                   [t["id"], *t["declarations"], *t.get("applications", [])])]
    if not matches:
        parser.error("No matching paper target.")
    declarations = load("audit/declaration-locations.json")
    applications = load("audit/application-locations.json")
    mathlib = next(p for p in load("lake-manifest.json")["packages"] if p["name"] == "mathlib")
    for t in matches:
        pages = ", ".join(map(str, t["pages"])) or "unassigned"
        if t["approximate_pages"]:
            pages = "approx. " + pages
        print(f"{t['number'] or '—'}  {t['id']}  [{t['category']} / {t['status']}]")
        print(f"  Page {pages}   {t['paper_ref']}")
        for field, refs in (("applications", applications), ("declarations", declarations)):
            for name in t.get(field, []):
                path = refs[name]
                if path.startswith("Mathlib/"):
                    path = f"{mathlib['url']}/blob/{mathlib['rev']}/{path}"
                print(f"  {field[:-1]}  {name}\n    {path}")
        print()


if __name__ == "__main__":
    main()
