import ErdosHunt

/-! Axiom audit: only `propext`, `Classical.choice`, `Quot.sound` are allowed.
Run: `lake env lean scripts/axioms.lean > axioms.log && python3 scripts/check_axioms.py axioms.log` -/

-- P1F certificate infrastructure (ErdosHunt/P1FCheck.lean)
#print axioms P1FCheck.checkP1F_sound
#print axioms P1FCheck.checkCyclicP1F_sound
#print axioms P1FCheck.exists_of_checkP1F
#print axioms P1FCheck.exists_of_checkCyclicP1F
-- end-to-end tests (ErdosHunt/P1FTests.lean)
#print axioms P1FCheck.TestK8.perfect
#print axioms P1FCheck.TestK30Table.perfect
#print axioms P1FCheck.TestK68.perfect
#print axioms P1FCheck.TestK30List.perfect
#print axioms P1FCheck.TestK48Generic.perfect
