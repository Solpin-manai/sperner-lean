#!/usr/bin/env python3
"""check_complete.py - is Sperner's lemma really proved in this repository?

Passes (exit 0) only when all three hold:
  1. tools/Statement.lean elaborates: the main theorem and its definitions are the ones stated there.
  2. Lean reports that Geometry.Triangulation.sperner depends on no axiom outside the three standard
     ones. A remaining `sorry` anywhere under the theorem shows up here as `sorryAx`.
  3. No `axiom` declaration and no `sorry` token is left in Mathlibb/ (so no unfinished side lemma
     is merged as if done).

Needs the library built first (`lake build`). Run from the repository root:
    python tools/check_complete.py
"""
import os
import re
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
THEOREM = "Geometry.Triangulation.sperner"


def lean(path):
    p = subprocess.run(["lake", "env", "lean", path], cwd=ROOT, capture_output=True, text=True,
                       encoding="utf-8", errors="replace")
    return p.returncode, (p.stdout or "") + (p.stderr or "")


def strip_comments(src):
    src = re.sub(r"/-.*?-/", " ", src, flags=re.S)       # block comments (nesting is not used here)
    return re.sub(r"--[^\n]*", " ", src)


def main():
    bad = []

    # 3. the source itself
    lib = os.path.join(ROOT, "Mathlibb")
    for name in sorted(os.listdir(lib)):
        if not name.endswith(".lean"):
            continue
        code = strip_comments(open(os.path.join(lib, name), encoding="utf-8").read())
        n_sorry = len(re.findall(r"\bsorry\b", code))
        n_axiom = len(re.findall(r"^\s*(?:private\s+|protected\s+)?axiom\b", code, flags=re.M))
        if n_sorry:
            bad.append(f"Mathlibb/{name}: {n_sorry} sorry")
        if n_axiom:
            bad.append(f"Mathlibb/{name}: {n_axiom} axiom declaration(s)")

    # 1. the statement
    rc, out = lean(os.path.join("tools", "Statement.lean"))
    if rc != 0 or "error" in out:
        bad.append("tools/Statement.lean does not elaborate:\n" + out.strip()[:2000])

    # 2. the axioms under the theorem
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=ROOT, delete=False, encoding="utf-8") as f:
        f.write(f"import Mathlibb.Sperner\n#print axioms {THEOREM}\n")
        tmp = f.name
    try:
        rc, out = lean(os.path.basename(tmp))
    finally:
        os.unlink(tmp)
    flat = " ".join(out.split())
    if rc != 0:
        bad.append("could not print the axioms:\n" + out.strip()[:2000])
    elif "does not depend on any axioms" in flat:
        pass
    else:
        m = re.search(r"depends on axioms: \[(.*?)\]", flat)
        if not m:
            bad.append("unexpected answer to #print axioms:\n" + out.strip()[:2000])
        else:
            used = {a.strip() for a in m.group(1).split(",") if a.strip()}
            extra = sorted(used - ALLOWED)
            if extra:
                bad.append(f"{THEOREM} depends on: {', '.join(extra)}")

    if bad:
        print("NOT COMPLETE")
        for b in bad:
            print(" -", b)
        return 1
    print(f"COMPLETE: {THEOREM} is proved; axioms within {sorted(ALLOWED)}; no sorry, no axiom in Mathlibb/.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
