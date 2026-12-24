module

public import F17.Main

/-!
# Solution: extremality of Fock-bounded beam-splitter states (OQM F17)

The theorems `F17.familyNotExtreme` (the headline theorem) and `F17.beamSplitterExtremality_false`
(its corollary) of `Challenge.lean` are proved in `F17/Main.lean`, from the definitions of
`F17/Defs.lean`, which are those of `Challenge.lean`. Comparator checks that the two statements and
the definitions they use agree, and that the proofs use only the axioms `propext`,
`Classical.choice` and `Quot.sound`.
-/
