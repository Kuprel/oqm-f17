module

public import Mathlib

/-!
# Challenge: extremality of Fock-bounded beam-splitter states (OQM F17)

Van Herstraeten, Davis, Dias, Prata, Cerf and Chabaud ("Extreme non-negative Wigner functions",
arXiv:2512.14831v3, Section 6, "Conclusion and open problems") ask: for any two pure states
`ψ, χ` with finite Fock support, is the beam-splitter state `σ(ψ, χ)`, the state of one output mode
after `ψ ⊗ χ` passes through a balanced beam splitter, an extreme point of the convex set `D₊` of
single-mode states with nonnegative Wigner function? This is `BeamSplitterExtremality`.

The answer is negative. The Omega Institute (trureturing repository, pull request #14609) claimed
the family of counterexamples `FamilyNotExtreme`: for every `a > 0` the beam-splitter state of
`(|0⟩ ± a|2⟩)/√(1+a²)` lies in `D₊` but is not an extreme point of it.

States are infinite matrices `ρ m n = ⟨m|ρ|n⟩` in the Fock basis. The definitions below are copied
without change from `F17/Defs.lean`. The two theorems at the end are proved in `F17/Main.lean`: the
headline theorem `familyNotExtreme` and its corollary `beamSplitterExtremality_false`. Here each
`sorry` marks a statement to be proved; it is not a proof.
-/

open scoped ComplexOrder Nat
open Polynomial

@[expose] public noncomputable section

namespace F17

/-- Density operators in the Fock basis: `ρ` is positive semidefinite and its diagonal sums to one.
These are exactly the matrices of the positive trace-class operators of trace one on `ℓ²(ℕ)`. -/
def IsState (ρ : ℕ → ℕ → ℂ) : Prop :=
  (∀ v : ℕ →₀ ℂ, 0 ≤ ∑ m ∈ v.support, ∑ n ∈ v.support, star (v m) * ρ m n * v n) ∧
  HasSum (fun n => ρ n n) 1

/-- The matrix element `⟨m| D(α) |n⟩` of the displacement operator
`D(α) = exp(α a† - α* a) = e^{-|α|²/2} e^{α a†} e^{-α* a}`. -/
def displacement (α : ℂ) (m n : ℕ) : ℂ :=
  Real.exp (-‖α‖ ^ 2 / 2) * ∑ k ∈ Finset.range (min m n + 1),
    (√(m ! * n !) : ℂ) / (k ! * (m - k)! * (n - k)!) * α ^ (m - k) * (-star α) ^ (n - k)

/-- The Wigner function `W_ρ(α) = (2/π) Tr[ρ Π(α)]`, with the displaced parity
`Π(α) = D(α) (-1)^{a†a} D(α)† = D(2α) (-1)^{a†a}`. -/
def wigner (ρ : ℕ → ℕ → ℂ) (α : ℂ) : ℂ :=
  2 / Real.pi * ∑' m, ∑' n, ρ m n * (displacement (2 * α) n m * (-1) ^ m)

/-- `D₊`: the states whose Wigner function is nonnegative everywhere. -/
def WignerPositive : Set (ℕ → ℕ → ℂ) := {ρ | IsState ρ ∧ ∀ α, 0 ≤ wigner ρ α}

/-- The matrix element `⟨m, n| U |j, k⟩` of the balanced beam splitter `U = exp(π/4 (a† b - a b†))`.
As `U a† U† = (a† - b†)/√2` and `U b† U† = (a† + b†)/√2`,
`U |j, k⟩ = ((a† - b†)/√2)^j ((a† + b†)/√2)^k |0, 0⟩ / √(j! k!)`, and the coefficient of
`a†^m b†^n` in `(a† - b†)^j (a† + b†)^k`, for `m + n = j + k`, is that of `X^m` in
`(X - 1)^j (X + 1)^k`. -/
def beamSplitter (j k m n : ℕ) : ℂ :=
  if m + n = j + k then
    (√(m ! * n ! / (j ! * k !)) / √2 ^ (j + k) * ((X - 1) ^ j * (X + 1) ^ k : ℝ[X]).coeff m : ℝ)
  else 0

/-- A pure state with finite Fock support: a normalized finitely supported vector. -/
def IsFockBoundedPure (ψ : ℕ →₀ ℂ) : Prop := ∑ n ∈ ψ.support, ‖ψ n‖ ^ 2 = 1

/-- The amplitude `⟨m, n| U (ψ ⊗ χ)⟩` of the state after the beam splitter. -/
def outputAmplitude (ψ χ : ℕ →₀ ℂ) (m n : ℕ) : ℂ :=
  ∑ j ∈ ψ.support, ∑ k ∈ χ.support, ψ j * χ k * beamSplitter j k m n

/-- The beam-splitter state `σ(ψ, χ) = Tr₂[U (|ψ⟩⟨ψ| ⊗ |χ⟩⟨χ|) U†]`. -/
def beamSplitterState (ψ χ : ℕ →₀ ℂ) (m m' : ℕ) : ℂ :=
  ∑' n, outputAmplitude ψ χ m n * star (outputAmplitude ψ χ m' n)

/-- **OQM F17, the question.** Every beam-splitter state of two Fock-bounded pure states is an
extreme point of the set of Wigner-positive states. -/
def BeamSplitterExtremality : Prop :=
  ∀ ψ χ : ℕ →₀ ℂ, IsFockBoundedPure ψ → IsFockBoundedPure χ →
    beamSplitterState ψ χ ∈ Set.extremePoints ℝ WignerPositive

/-- The vector `(|0⟩ + a |2⟩) / √(1 + a²)`. -/
def evenState (a : ℝ) : ℕ →₀ ℂ :=
  Finsupp.single 0 ((1 / √(1 + a ^ 2) : ℝ) : ℂ) + Finsupp.single 2 ((a / √(1 + a ^ 2) : ℝ) : ℂ)

/-- The claimed counterexamples: for every `a > 0` the beam-splitter state of `(|0⟩ ± a|2⟩)/√(1+a²)`
is Wigner-positive but is not an extreme point. -/
def FamilyNotExtreme : Prop :=
  ∀ a : ℝ, 0 < a → IsFockBoundedPure (evenState a) ∧ IsFockBoundedPure (evenState (-a)) ∧
    beamSplitterState (evenState a) (evenState (-a)) ∈ WignerPositive ∧
    beamSplitterState (evenState a) (evenState (-a)) ∉ Set.extremePoints ℝ WignerPositive

/-- **OQM F17, the headline theorem.** For every `a > 0` the beam-splitter state of the
Fock-bounded pure states `(|0⟩ ± a|2⟩)/√(1+a²)` is Wigner-positive but not an extreme point of the
Wigner-positive states. The `sorry` marks the statement to be proved; the proof is in
`F17/Main.lean`. -/
theorem familyNotExtreme : FamilyNotExtreme := by
  sorry

/-- **OQM F17, the answer to the question is negative**: not every beam-splitter state of two
Fock-bounded pure states is an extreme point of `D₊`. The `sorry` marks the statement to be
proved; the proof, a corollary of `familyNotExtreme` at `a = 1/2`, is in `F17/Main.lean`. -/
theorem beamSplitterExtremality_false : ¬ BeamSplitterExtremality := by
  sorry

end F17
