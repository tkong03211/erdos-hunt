"""Fail if any `#print axioms` output mentions an axiom outside the standard three."""
import re, sys
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
text = open(sys.argv[1]).read()
bad = []
for m in re.finditer(r"depends on axioms: \[([^\]]*)\]", text):
    for ax in (a.strip() for a in m.group(1).split(",")):
        if ax and ax not in ALLOWED:
            bad.append(ax)
if bad:
    print("Disallowed axioms:", sorted(set(bad))); sys.exit(1)
print("check_axioms: OK")
