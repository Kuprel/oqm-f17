module

public import F17.Checks
public import F17.Perturbation

/-!
# OQM F17: a beam-splitter state of two Fock-bounded pure states need not be extreme

For every `a > 0` the beam-splitter state `σ` of `(|0⟩ ± a|2⟩)/√(1+a²)` is a Wigner-positive state
and the midpoint of two different Wigner-positive states (`familyMidpoint`), hence not an extreme
point of `D₊`. The headline theorem `familyNotExtreme` states this for the whole family, including
the membership of `σ` in `D₊`. Its corollary `beamSplitterExtremality_false`, at `a = 1/2`, answers
the question of Van Herstraeten, Davis, Dias, Prata, Cerf and Chabaud ("Extreme non-negative
Wigner functions", arXiv:2512.14831v3, Section 6) in the negative.

The family of counterexamples and the idea of the proof are due to The Omega Institute
(trureturing repository, pull request #14609, "Refute finite-Fock beam-splitter extremality with
a positive-parameter family"). Up to a Gaussian factor, the Wigner function of `σ` is a sum of two
squares `R² + I²`, and a Hermitian operator `H` on the same Fock levels has a Wigner function
proportional to `I²`. So `σ` is the midpoint of two Wigner-positive states obtained by moving it a
little along `H` in opposite directions, with the trace kept equal to one.

The proof is in `F17/Output.lean` (the state after the beam splitter), `F17/Wigner.lean` (Wigner
functions and positivity on the Fock levels involved) and `F17/Perturbation.lean` (the two states
around `σ`). `F17/Checks.lean` is not needed for the proof: it shows that the displacement
operator, the beam splitter, the Wigner function and the extreme points of the statement are those
of the source. Version 2 of this package (`F17/MainMore.lean`) proves this more directly: the
closed formulas are the operator exponentials, `wigner` is the trace `(2/π) Tr[ρ Π(α)]` for every
state, and the matrices with `IsState` are the density operators.
-/

@[expose] public noncomputable section

namespace F17

/-- The size of the perturbation. -/
def eps (a : ℝ) : ℝ := a ^ 6 / (100 * (1 + a ^ 2) ^ 2)

lemma eps_pos {a : ℝ} (ha : 0 < a) : 0 < eps a := by
  unfold eps
  positivity

lemma eps_bound {a : ℝ} (ha : 0 < a) : |eps a| * (100 * (1 + a ^ 2) ^ 2) ≤ a ^ 6 := by
  rw [abs_of_pos (eps_pos ha), eps, div_mul_cancel₀ _ (by positivity)]

/-- The beam-splitter states of the family are Wigner-positive states. -/
theorem family_mem {a : ℝ} (ha : 0 < a) :
    beamSplitterState (evenState a) (evenState (-a)) ∈ WignerPositive := by
  rw [beamSplitterState_eq_pert]
  exact pert_mem ha (by simpa using (by positivity : 0 ≤ a ^ 6))

/-- **The explicit decomposition**: for every `a > 0` the beam-splitter state of the family is the
midpoint of two distinct Wigner-positive states, both supported on the Fock levels up to `4`. -/
theorem familyMidpoint {a : ℝ} (ha : 0 < a) :
    ∃ ρ₁ ∈ WignerPositive, ∃ ρ₂ ∈ WignerPositive, ρ₁ ≠ ρ₂ ∧
      beamSplitterState (evenState a) (evenState (-a)) = (1 / 2 : ℝ) • (ρ₁ + ρ₂) ∧
      ∀ m n, 4 < m ∨ 4 < n → ρ₁ m n = 0 ∧ ρ₂ m n = 0 := by
  refine ⟨pert a (eps a), pert_mem ha (eps_bound ha), pert a (-eps a), pert_mem ha ?_,
    pert_ne ha (eps_pos ha), ?_, fun m n h => ⟨pert_support a _ h, pert_support a _ h⟩⟩
  · rw [abs_neg]
    exact eps_bound ha
  · rw [beamSplitterState_eq_pert]
    exact pert_midpoint a (eps a)

/-- A midpoint of two distinct points of a set is not an extreme point of the set. -/
lemma notMem_extremePoints_of_midpoint {S : Set (ℕ → ℕ → ℂ)} {σ ρ₁ ρ₂ : ℕ → ℕ → ℂ}
    (h1 : ρ₁ ∈ S) (h2 : ρ₂ ∈ S) (hne : ρ₁ ≠ ρ₂) (hσ : σ = (1 / 2 : ℝ) • (ρ₁ + ρ₂)) :
    σ ∉ Set.extremePoints ℝ S := by
  intro h
  obtain ⟨e1, e2⟩ := (mem_extremePoints.1 h).2 ρ₁ h1 ρ₂ h2
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [hσ, smul_add]⟩
  exact hne (e1.trans e2.symm)

/-- **OQM F17, the headline theorem.** For every `a > 0` the beam-splitter state of the
Fock-bounded pure states `(|0⟩ ± a|2⟩)/√(1+a²)` is Wigner-positive but not an extreme point of the
Wigner-positive states. -/
theorem familyNotExtreme : FamilyNotExtreme := by
  intro a ha
  obtain ⟨ρ₁, h1, ρ₂, h2, hne, hσ, -⟩ := familyMidpoint ha
  exact ⟨isFockBoundedPure_evenState a, isFockBoundedPure_evenState (-a), family_mem ha,
    notMem_extremePoints_of_midpoint h1 h2 hne hσ⟩

/-- **OQM F17, the answer to the question is negative**: not every beam-splitter state of two
Fock-bounded pure states is an extreme point of `D₊`. A corollary of `familyNotExtreme` at
`a = 1/2`. -/
theorem beamSplitterExtremality_false : ¬ BeamSplitterExtremality := by
  intro h
  obtain ⟨h1, h2, -, h4⟩ := familyNotExtreme (1 / 2) (by norm_num)
  exact h4 (h _ _ h1 h2)

/-- The same answer with the definition of the source: a point `σ` is extreme if `σ = (ρ₁ + ρ₂)/2`
with `ρ₁, ρ₂` in the set forces `ρ₁ = ρ₂ = σ`. -/
theorem beamSplitterExtremality_false_midpoints :
    ¬ ∀ ψ χ : ℕ →₀ ℂ, IsFockBoundedPure ψ → IsFockBoundedPure χ →
      ∀ ρ₁ ∈ WignerPositive, ∀ ρ₂ ∈ WignerPositive,
        beamSplitterState ψ χ = (1 / 2 : ℝ) • (ρ₁ + ρ₂) →
          ρ₁ = beamSplitterState ψ χ ∧ ρ₂ = beamSplitterState ψ χ := by
  intro h
  obtain ⟨ρ₁, h1, ρ₂, h2, hne, hσ, -⟩ := familyMidpoint (a := 1 / 2) (by norm_num)
  obtain ⟨e1, e2⟩ := h _ _ (isFockBoundedPure_evenState _) (isFockBoundedPure_evenState _)
    ρ₁ h1 ρ₂ h2 hσ
  exact hne (e1.trans e2.symm)

end F17
