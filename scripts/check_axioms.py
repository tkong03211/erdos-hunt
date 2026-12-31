"""Fail if `#print axioms` output mentions a non-standard axiom, reports an error,
or contains no axiom report at all."""
import re, sys
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
text = open(sys.argv[1]).read()
if re.search(r"(^|\s)error:", text):
    print("Lean reported an error:\n" + text); sys.exit(1)
reports = re.findall(r"depends on axioms: \[([^\]]*)\]|does not depend on any axioms", text)
if not reports:
    print("No #print axioms output found"); sys.exit(1)
bad = []
for m in re.finditer(r"depends on axioms: \[([^\]]*)\]", text):
    for ax in (a.strip() for a in m.group(1).split(",")):
        if ax and ax not in ALLOWED:
            bad.append(ax)
if bad:
    print("Disallowed axioms:", sorted(set(bad))); sys.exit(1)
print(f"check_axioms: OK ({len(reports)} reports)")
