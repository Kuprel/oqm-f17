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
without change from `F17/Defs.lean`. After them come the headline theorem `familyNotExtreme` and
its corollary `beamSplitterExtremality_false`, proved in `F17/Main.lean`.

Version 2 of this package adds the definitions after the heading "Version 2 of the package". They
state that the closed formulas and `IsState` describe the operators of the source, that the other
beam-splitter conventions give the same state for the family, and two further claims of the
source: beam-splitter states are Wigner-positive, and without the Fock-bounded hypothesis the
answer is negative. The eleven theorems about them, in the namespace `F17.MainMore`, are proved
in `F17/MainMore.lean`. `Solution.lean` imports both proof files.

Each `sorry` below marks a statement to be proved; it is not a proof.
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

/-! ## Version 2 of the package: bridges to the physics, and the source's other claims

The statements below were added in version 2 of this package, after those of version 1. They have
the same text and the same order here and in `Challenge.lean`, so that Lean elaborates them
identically in both files: Lean names an auxiliary proof inside a definition (such as the proof
behind a numeral) after the first definition of the file that needs it, and Comparator compares
these names. They were first written in `F17/DefsMore.lean`, which now only re-exports them.
`F17/MainMore.lean` proves one theorem for each proposition.

The definitions of version 1 use closed formulas for the matrix elements of the beam splitter, of
the displacement operator and of the Wigner function, and `IsState` for density operators. The
first six propositions concern these choices: each is the object of the source (Van Herstraeten,
Davis, Dias, Prata, Cerf and Chabaud, "Extreme non-negative Wigner functions",
arXiv:2512.14831v3), and the other beam-splitter conventions give the same state for the family.
The other five state two further claims of the source: beam-splitter states are Wigner-positive
(four statements, for wider and wider classes of inputs), and without the Fock-bounded hypothesis
the answer to the question is negative.

* `BeamSplitterIsExp`: the closed formula `beamSplitter` is the matrix of
  `U = exp(π/4 (a† b - a b†))` (the source's `Û_η = exp(θ(a† b - a b†))`, `η = cos² θ = 1/2`,
  Section 2.2). The generator keeps the total photon number, so `U` is the direct sum of honest
  matrix exponentials (Mathlib's `NormedSpace.exp`) of its finite blocks.
* `BeamSplitterConventions`: the opposite sign `exp(-π/4 (a† b - a b†))` (which is the convention
  of the pull request's repository, the parity on the second mode), keeping the other output mode,
  and exchanging the two inputs all give the same state for the family `(|0⟩ ± a|2⟩)/√(1+a²)`.
* `DisplacementIsExp`: the closed formula `displacement α` is the matrix of
  `D(α) = exp(α a† - α* a)`: its matrix elements are the sums of the exponential series
  `∑ₖ ⟨m|(α a† - α* a)^k|n⟩ / k!` (Fock states are analytic vectors of the generator).
* `WignerIsTrace`: `wigner ρ α = (2/π) Tr[ρ Π(α)]` with `Π(α) = D(α) (-1)^{a†a} D(α)†`
  (the source's definition, Section 2.1, equation `weyl_transform`) for matrices of finite
  support, and `D(α) (-1)^{a†a} D(α)† = D(2α) (-1)^{a†a}`.
* `StatesAreDensityOperators`: the matrices with `IsState` are exactly the matrices of the density
  operators on `ℓ²(ℕ)`, the positive trace-class operators of trace one (the source's `𝒟`,
  Section 2).
* `WignerIsTraceForStates`: for every state, the series of `wigner` converge, and their value is
  `(2/π) Tr[T Π(α)]` for the density operator `T` of the state and the unitary operators `D(α)`,
  `(-1)^{a†a}`, in every Hilbert basis.
* `BeamSplitterStatesWignerPositive`: every beam-splitter state of two Fock-bounded pure states is
  Wigner-positive (the source, caption of Figure 3: "Beam-splitter states are always Wigner
  positive"; Section 3.1: their Wigner function "corresponds to the absolute square of a cross
  Wigner function").
* `BeamSplitterStatesWignerPositiveL2`: the same for all unit vectors of `ℓ²(ℕ)`, with the
  beam-splitter state `beamSplitterStateL2` of square-summable inputs, which agrees with
  `beamSplitterState` on finitely supported ones.
* `SeparableBeamSplitterStatesWignerPositive`: the same for the source's definition of a
  beam-splitter state, `Tr₂[U ρ_sep U†]` (`bsOutput`), for every finite or countable convex
  combination `ρ_sep` of product states (`IsSeparable`).
* `SeparableClosureBeamSplitterStatesWignerPositive`: the same for every two-mode state in the
  closure of the separable states for the truncated trace norm `twoModeTraceNorm`
  (`IsSeparableClosure`). This closure contains Werner's trace-norm closure of the separable
  states (and is equal to it).
* `SqueezedVacuaNotExtreme`: without the Fock-bounded hypothesis the answer to the question is
  negative (the source, Section 6: "the answer is negative when the Fock-bounded condition is
  removed, as can be seen by considering the beam-splitter state obtained from two squeezed vacuum
  states of orthogonal quadratures").
-/

/-! ### Ladder operators -/

/-- `⟨m| a |n⟩`: the annihilation operator, `a |n⟩ = √n |n - 1⟩`. -/
def annihilation (m n : ℕ) : ℂ := if m + 1 = n then ((√n : ℝ) : ℂ) else 0

/-- `⟨m| a† |n⟩ = ⟨n| a |m⟩`: the creation operator, `a† |n⟩ = √(n + 1) |n + 1⟩`. -/
def creation (m n : ℕ) : ℂ := annihilation n m

/-! ### 1. The beam splitter is `exp(π/4 (a† b - a b†))` -/

/-- `⟨m, n| (a† b - a b†) |j, k⟩ = ⟨m|a†|j⟩ ⟨n|b|k⟩ - ⟨m|a|j⟩ ⟨n|b†|k⟩`, the generator of the
balanced beam splitter, with `a` acting on the first mode and `b` on the second. -/
def bsGenerator (j k m n : ℕ) : ℂ :=
  creation m j * annihilation n k - annihilation m j * creation n k

/-- The block of `a† b - a b†` on the states of total photon number `N`, in the basis
`|i, N - i⟩`, `i = 0, …, N`. -/
def bsBlock (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun i l => bsGenerator l (N - l) i (N - i)

/-- **The beam splitter is `exp(π/4 (a† b - a b†))`.** The generator keeps the total photon number
(its matrix elements between different totals vanish), so the exponential is the direct sum of the
matrix exponentials of its blocks; on the block of total photon number `N` this matrix exponential
has the matrix elements `⟨i, N - i| U |l, N - l⟩ = beamSplitter l (N - l) i (N - i)`. (Outside the
blocks, `beamSplitter j k m n = 0` when `m + n ≠ j + k`, by its definition.) -/
def BeamSplitterIsExp : Prop :=
  (∀ j k m n : ℕ, m + n ≠ j + k → bsGenerator j k m n = 0) ∧
  ∀ (N : ℕ) (i l : Fin (N + 1)),
    NormedSpace.exp (((Real.pi / 4 : ℝ) : ℂ) • bsBlock N) i l =
      beamSplitter (l : ℕ) (N - l) (i : ℕ) (N - i)

/-! ### 2. Other beam-splitter conventions -/

/-- `⟨m, n| U₋ |j, k⟩` for the opposite sign `U₋ = exp(-π/4 (a† b - a b†))`. As
`U₋ a† U₋† = (a† + b†)/√2` and `U₋ b† U₋† = (b† - a†)/√2`, the coefficient of `a†^m b†^n` in
`(a† + b†)^j (b† - a†)^k`, for `m + n = j + k`, is that of `X^m` in `(X + 1)^j (1 - X)^k`. -/
def beamSplitterNeg (j k m n : ℕ) : ℂ :=
  if m + n = j + k then
    (√(m ! * n ! / (j ! * k !)) / √2 ^ (j + k) * ((X + 1) ^ j * (1 - X) ^ k : ℝ[X]).coeff m : ℝ)
  else 0

/-- The amplitude `⟨m, n| U (ψ ⊗ χ)⟩` for a beam splitter with matrix elements
`U j k m n = ⟨m, n| U |j, k⟩`. -/
def outputAmplitudeOf (U : ℕ → ℕ → ℕ → ℕ → ℂ) (ψ χ : ℕ →₀ ℂ) (m n : ℕ) : ℂ :=
  ∑ j ∈ ψ.support, ∑ k ∈ χ.support, ψ j * χ k * U j k m n

/-- The state of the first mode of a two-mode pure state with amplitudes `A m n`: the partial
trace over the second mode. -/
def keepFirst (A : ℕ → ℕ → ℂ) (m m' : ℕ) : ℂ := ∑' n, A m n * star (A m' n)

/-- The state of the second mode of a two-mode pure state with amplitudes `A m n`: the partial
trace over the first mode. -/
def keepSecond (A : ℕ → ℕ → ℂ) (n n' : ℕ) : ℂ := ∑' m, A m n * star (A m n')

/-- **The other beam-splitter conventions give the same state for the family.** The closed formula
`beamSplitterNeg` is the matrix of `exp(-π/4 (a† b - a b†))`; it is `beamSplitter` conjugated by
the parity `(-1)^{b†b}` of the second mode (the convention of the pull request's repository). For
every real `a`, with either sign of the beam splitter, either order of the two inputs
`(|0⟩ ± a|2⟩)/√(1+a²)`, and either output mode kept, the state is
`beamSplitterState (evenState a) (evenState (-a))`. -/
def BeamSplitterConventions : Prop :=
  (∀ (N : ℕ) (i l : Fin (N + 1)),
    NormedSpace.exp (((-(Real.pi / 4) : ℝ) : ℂ) • bsBlock N) i l =
      beamSplitterNeg (l : ℕ) (N - l) (i : ℕ) (N - i)) ∧
  (∀ j k m n : ℕ, beamSplitterNeg j k m n = (-1) ^ (k + n) * beamSplitter j k m n) ∧
  ∀ a : ℝ, ∀ U ∈ ({beamSplitter, beamSplitterNeg} : Set (ℕ → ℕ → ℕ → ℕ → ℂ)),
    ∀ p ∈ ({(evenState a, evenState (-a)), (evenState (-a), evenState a)} :
        Set ((ℕ →₀ ℂ) × (ℕ →₀ ℂ))),
      keepFirst (outputAmplitudeOf U p.1 p.2) = beamSplitterState (evenState a) (evenState (-a)) ∧
      keepSecond (outputAmplitudeOf U p.1 p.2) = beamSplitterState (evenState a) (evenState (-a))

/-! ### 3. The displacement operator is `exp(α a† - α* a)` -/

/-- `⟨m| (α a† - α* a) |n⟩`, the generator of the displacement operator. -/
def dispGenerator (α : ℂ) (m n : ℕ) : ℂ := α * creation m n - star α * annihilation m n

/-- `⟨m| (α a† - α* a)^k |n⟩`, the matrix powers of the generator. Each row of the generator has
at most two nonzero entries, so every sum is finite. -/
def dispGeneratorPow (α : ℂ) : ℕ → ℕ → ℕ → ℂ
  | 0, m, n => if m = n then 1 else 0
  | k + 1, m, n => ∑' l, dispGenerator α m l * dispGeneratorPow α k l n

/-- **The displacement operator is `exp(α a† - α* a)`.** The generator is unbounded, but every Fock
state `|n⟩` is an analytic vector for it: `D(α)|n⟩ = ∑ₖ (α a† - α* a)^k |n⟩ / k!`. In matrix
elements: the series `∑ₖ ⟨m|(α a† - α* a)^k|n⟩ / k!` converges to `displacement α m n`. -/
def DisplacementIsExp : Prop :=
  ∀ (α : ℂ) (m n : ℕ), HasSum (fun k => dispGeneratorPow α k m n / k !) (displacement α m n)

/-! ### 4. The Wigner function is `(2/π) Tr[ρ Π(α)]` -/

/-- `⟨m| Π(α) |n⟩` for the displaced parity `Π(α) = D(α) (-1)^{a†a} D(α)†`: the matrix product
`∑ₖ ⟨m|D(α)|k⟩ (-1)^k ⟨k|D(α)†|n⟩`, with `⟨k|D(α)†|n⟩ = ⟨n|D(α)|k⟩*`. -/
def displacedParity (α : ℂ) (m n : ℕ) : ℂ :=
  ∑' k, displacement α m k * (-1) ^ k * star (displacement α n k)

/-- **The Wigner function is `(2/π) Tr[ρ Π(α)]`.** The series of `⟨m|Π(α)|n⟩` converges, and
`Π(α) = D(α) (-1)^{a†a} D(α)† = D(2α) (-1)^{a†a}`. For a matrix `ρ` supported on a finite set `s`
of Fock levels, `Tr[ρ Π(α)] = ∑_{m ∈ s} ∑_{n ∈ s} ρ_{mn} Π(α)_{nm}` is a finite sum and
`wigner ρ α = (2/π) Tr[ρ Π(α)]`. States of infinite Fock support: `WignerIsTraceForStates`. -/
def WignerIsTrace : Prop :=
  (∀ (α : ℂ) (m n : ℕ), HasSum
    (fun k => displacement α m k * (-1) ^ k * star (displacement α n k))
    (displacedParity α m n)) ∧
  (∀ (α : ℂ) (m n : ℕ), displacedParity α m n = displacement (2 * α) m n * (-1) ^ n) ∧
  (∀ (ρ : ℕ → ℕ → ℂ) (s : Finset ℕ), (∀ m n, ρ m n ≠ 0 → m ∈ s ∧ n ∈ s) → ∀ α : ℂ,
    wigner ρ α = 2 / Real.pi * ∑ m ∈ s, ∑ n ∈ s, ρ m n * displacedParity α n m)

/-! ### 5. States are density operators -/

/-- The Fock state `|n⟩ ∈ ℓ²(ℕ)`. -/
def fockVector (n : ℕ) : lp (fun _ : ℕ => ℂ) 2 := lp.single 2 n 1

/-- A density operator on `ℓ²(ℕ)`: a positive operator whose trace is one. For a positive
operator `T` the sum `∑ₙ ⟨bₙ, T bₙ⟩` is the same for every orthonormal basis `b`; it is finite
exactly when `T` is trace class, and it is then the trace of `T`. -/
def IsDensityOperator (T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) : Prop :=
  T.IsPositive ∧
    ∀ b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2), HasSum (fun n => inner ℂ (b n) (T (b n))) 1

/-- **States are density operators.** A matrix satisfies `IsState` exactly when it is the matrix
`⟨m| T |n⟩` of a density operator `T` on `ℓ²(ℕ)`, and that operator is unique. -/
def StatesAreDensityOperators : Prop :=
  ∀ ρ : ℕ → ℕ → ℂ, IsState ρ ↔
    ∃! T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2, IsDensityOperator T ∧
    ∀ m n, ρ m n = inner ℂ (fockVector m) (T (fockVector n))

/-- **The Wigner function of every state is `(2/π) Tr[ρ Π(α)]`**, also for infinite Fock support.
Let `ρ` be a state and `α ∈ ℂ`.
* The two series of `wigner ρ α` converge: for each `m` the series over `n`, then the series over
  `m` of their sums. (A summable series in `ℂ` converges absolutely, so each of the two is
  absolutely convergent. Nothing is claimed about the double series over `(m, n)`.)
* There are unitary operators on `ℓ²(ℕ)` with the matrices `⟨m|D(α)|n⟩ = displacement α m n` and
  `⟨m|(-1)^{a†a}|n⟩ = δ_{mn} (-1)^n`.
* For any bounded operators `D`, `P` with these matrices, `D P D†` has the matrix
  `displacedParity α` of `WignerIsTrace`, and if `T` is the density operator with matrix `ρ`
  (`StatesAreDensityOperators`), then in every Hilbert basis `b` of `ℓ²(ℕ)`
  `∑ₙ (2/π) ⟨bₙ, T D P D† bₙ⟩ = wigner ρ α`: the trace of `T Π(α)`, `Π(α) = D(α) (-1)^{a†a} D(α)†`
  (the source's `W_ρ(α) = (2/π) Tr[ρ Π(α)]`, Section 2.1, equation `weyl_transform`). -/
def WignerIsTraceForStates : Prop :=
  ∀ ρ : ℕ → ℕ → ℂ, IsState ρ → ∀ α : ℂ,
    (∀ m, Summable fun n => ρ m n * (displacement (2 * α) n m * (-1) ^ m)) ∧
    Summable (fun m => ∑' n, ρ m n * (displacement (2 * α) n m * (-1) ^ m)) ∧
    (∃ D : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      D ∈ unitary (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) ∧
      ∀ m n, inner ℂ (fockVector m) (D (fockVector n)) = displacement α m n) ∧
    (∃ P : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      P ∈ unitary (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) ∧
      ∀ m n, inner ℂ (fockVector m) (P (fockVector n)) = if m = n then (-1) ^ n else 0) ∧
    ∀ D P : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      (∀ m n, inner ℂ (fockVector m) (D (fockVector n)) = displacement α m n) →
      (∀ m n, inner ℂ (fockVector m) (P (fockVector n)) = if m = n then (-1) ^ n else 0) →
      (∀ m n, inner ℂ (fockVector m)
        ((D ∘L P ∘L ContinuousLinearMap.adjoint D) (fockVector n)) = displacedParity α m n) ∧
      ∀ T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2, IsDensityOperator T →
        (∀ m n, ρ m n = inner ℂ (fockVector m) (T (fockVector n))) →
        ∀ b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2),
          HasSum (fun n => 2 / Real.pi *
            inner ℂ (b n) ((T ∘L D ∘L P ∘L ContinuousLinearMap.adjoint D) (b n))) (wigner ρ α)

/-! ### 6. Wigner positivity of beam-splitter states; inputs that are not Fock-bounded -/

/-- **Beam-splitter states are Wigner-positive**: for any two Fock-bounded pure states. The source,
caption of Figure 3 ("Beam-splitter state"): "Beam-splitter states are always Wigner positive";
Section 3.1: "all beam-splitter states `σ(ψ, φ)` fall into this category, since their Wigner
function corresponds to the absolute square of a cross Wigner function". -/
def BeamSplitterStatesWignerPositive : Prop :=
  ∀ ψ χ : ℕ →₀ ℂ, IsFockBoundedPure ψ → IsFockBoundedPure χ →
    beamSplitterState ψ χ ∈ WignerPositive

/-- `⟨n| S(r) |0⟩`, the squeezed vacuum for `S(r) = exp(r (a² - a†²)/2)`, `r` real:
`⟨2p| S(r) |0⟩ = (cosh r)^{-1/2} (-tanh r)^p √((2p)!) / (2^p p!)`, and `0` on odd levels.
`S(r)|0⟩` and `S(-r)|0⟩` are squeezed in orthogonal quadratures. -/
def squeezedVacuum (r : ℝ) (n : ℕ) : ℂ :=
  if Even n then
    (√(Real.cosh r)⁻¹ * (-Real.tanh r) ^ (n / 2) * √(n ! : ℝ) / (2 ^ (n / 2) * (n / 2)! : ℝ) : ℝ)
  else 0

/-- The amplitude `⟨m, n| U (ψ ⊗ χ)⟩` for any two square-summable inputs. The beam splitter keeps
the total photon number, so only the inputs `|j, m + n - j⟩` contribute and the sum is finite. -/
def outputAmplitudeL2 (ψ χ : ℕ → ℂ) (m n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (m + n + 1), ψ j * χ (m + n - j) * beamSplitter j (m + n - j) m n

/-- The beam-splitter state `Tr₂[U (|ψ⟩⟨ψ| ⊗ |χ⟩⟨χ|) U†]` for any two square-summable inputs. -/
def beamSplitterStateL2 (ψ χ : ℕ → ℂ) (m m' : ℕ) : ℂ :=
  ∑' n, outputAmplitudeL2 ψ χ m n * star (outputAmplitudeL2 ψ χ m' n)

/-- **Beam-splitter states of square-summable inputs are Wigner-positive.** The source, caption of
Figure 3: "Beam-splitter states are always Wigner positive". On finitely supported inputs
`beamSplitterStateL2` is `beamSplitterState`; and for all unit vectors `ψ`, `χ` of `ℓ²(ℕ)`, of
finite or infinite Fock support, `beamSplitterStateL2 ψ χ` is a Wigner-positive state. -/
def BeamSplitterStatesWignerPositiveL2 : Prop :=
  (∀ ψ χ : ℕ →₀ ℂ, beamSplitterStateL2 ψ χ = beamSplitterState ψ χ) ∧
  ∀ ψ χ : ℕ → ℂ, HasSum (fun n => ‖ψ n‖ ^ 2) 1 → HasSum (fun n => ‖χ n‖ ^ 2) 1 →
    beamSplitterStateL2 ψ χ ∈ WignerPositive

/-- The two-mode matrix `⟨p| U R U† |p'⟩` of a two-mode matrix `R`, `p = (m, n)`, with
`⟨m, n| U |j, k⟩ = beamSplitter j k m n`. `U` keeps the total photon number, so only the entries
`R (j, m + n - j) (j', m' + n' - j')` contribute and the sums are finite. -/
def bsConj (R : ℕ × ℕ → ℕ × ℕ → ℂ) (p p' : ℕ × ℕ) : ℂ :=
  ∑ j ∈ Finset.range (p.1 + p.2 + 1), ∑ j' ∈ Finset.range (p'.1 + p'.2 + 1),
    beamSplitter j (p.1 + p.2 - j) p.1 p.2 * R (j, p.1 + p.2 - j) (j', p'.1 + p'.2 - j') *
      beamSplitter j' (p'.1 + p'.2 - j') p'.1 p'.2

/-- The source's beam-splitter state `σ = Tr₂[U R U†]` of a two-mode state `R`. -/
def bsOutput (R : ℕ × ℕ → ℕ × ℕ → ℂ) (m m' : ℕ) : ℂ := ∑' n, bsConj R (m, n) (m', n)

/-- The product state `ρ_A ⊗ ρ_B`: `⟨j, k| ρ_A ⊗ ρ_B |j', k'⟩ = ⟨j| ρ_A |j'⟩ ⟨k| ρ_B |k'⟩`. -/
def productState (ρA ρB : ℕ → ℕ → ℂ) (p p' : ℕ × ℕ) : ℂ := ρA p.1 p'.1 * ρB p.2 p'.2

/-- The pure state `|ψ⟩⟨ψ|`. -/
def pureState (ψ : ℕ → ℂ) (m n : ℕ) : ℂ := ψ m * star (ψ n)

/-- A separable two-mode state: a convex combination `∑ᵢ wᵢ ρ_A^{(i)} ⊗ ρ_B^{(i)}` of product
states, finite or countable (a finite one has `wᵢ = 0` for all but finitely many `i`), converging
entry by entry. -/
def IsSeparable (R : ℕ × ℕ → ℕ × ℕ → ℂ) : Prop :=
  ∃ (w : ℕ → ℝ) (ρA ρB : ℕ → ℕ → ℕ → ℂ), (∀ i, 0 ≤ w i) ∧ HasSum w 1 ∧
    (∀ i, IsState (ρA i)) ∧ (∀ i, IsState (ρB i)) ∧
    ∀ p p', HasSum (fun i => (w i : ℂ) * productState (ρA i) (ρB i) p p') (R p p')

/-- **Beam-splitter states of separable inputs are Wigner-positive.** The source, Definition
"Beam-splitter state" (Section 2.2, "The Husimi function"): "A beam-splitter state `σ` is the
single-mode output of a balanced beam-splitter acting on a separable state `ρ_sep`, i.e.
`σ = Tr₂[U_{1/2} ρ_sep U_{1/2}†]`"; caption of Figure 3: "Beam-splitter states are always Wigner
positive". For product pure inputs `bsOutput` is `beamSplitterStateL2`; and for every separable
`R` (`IsSeparable`: finite or countable convex combinations of product states), `bsOutput R` is a
Wigner-positive state. -/
def SeparableBeamSplitterStatesWignerPositive : Prop :=
  (∀ ψ χ : ℕ → ℂ,
    bsOutput (productState (pureState ψ) (pureState χ)) = beamSplitterStateL2 ψ χ) ∧
  ∀ R : ℕ × ℕ → ℕ × ℕ → ℂ, IsSeparable R → bsOutput R ∈ WignerPositive

/-- A two-mode state: a positive semidefinite matrix on pairs of photon numbers with trace one,
the two-mode analogue of `IsState`. -/
def IsTwoModeState (R : ℕ × ℕ → ℕ × ℕ → ℂ) : Prop :=
  (∀ v : ℕ × ℕ →₀ ℂ, 0 ≤ ∑ p ∈ v.support, ∑ p' ∈ v.support, star (v p) * R p p' * v p') ∧
    HasSum (fun p => R p p) 1

/-- The two-mode Fock levels `|j, k⟩` with total photon number `j + k ≤ N`. -/
def photonBlock (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun p => p.1 + p.2 ≤ N

/-- The truncation `P_N X P_N` of a two-mode matrix to the levels of `photonBlock N`, as a finite
matrix. -/
def truncTwoMode (X : ℕ × ℕ → ℕ × ℕ → ℂ) (N : ℕ) :
    Matrix (photonBlock N) (photonBlock N) ℂ :=
  fun p p' => X p p'

/-- The trace norm of a finite square matrix: the sum of its singular values (Mathlib's
`LinearMap.singularValues` of the matrix acting on Euclidean space). -/
def matTraceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  (Matrix.toEuclideanLin A).singularValues.sum fun _ s => s

/-- The trace norm of a two-mode matrix, `‖X‖₁ = sup_N ‖P_N X P_N‖₁` (in `[0, ∞]`), with the
truncations `truncTwoMode X N`. For a trace-class `X` this is the usual trace norm
`Tr √(X† X)`: compressing by the projection `P_N` does not increase the trace norm, and
`P_N X P_N → X` in trace norm. In particular it never exceeds `Tr √(X† X)`, so every
approximation in the usual trace norm is one for `twoModeTraceNorm`; and for a two-mode state
`R` it is `Tr R = 1` (`twoModeTraceNorm_of_isTwoModeState`). -/
def twoModeTraceNorm (X : ℕ × ℕ → ℕ × ℕ → ℂ) : ENNReal :=
  ⨆ N, ENNReal.ofReal (matTraceNorm (truncTwoMode X N))

/-- **Separable states in Werner's sense**: the two-mode states in the trace-norm closure of the
separable states `IsSeparable` (the countable convex combinations of product states). This is the
closure of the convex hull of the product states, the definition of separability for
infinite-dimensional systems (Werner; Holevo, Shirokov and Werner). -/
def IsSeparableClosure (R : ℕ × ℕ → ℕ × ℕ → ℂ) : Prop :=
  IsTwoModeState R ∧ ∀ ε : ℝ, 0 < ε → ∃ R' : ℕ × ℕ → ℕ × ℕ → ℂ, IsSeparable R' ∧
    twoModeTraceNorm (fun p p' => R p p' - R' p p') < ENNReal.ofReal ε

/-- **Beam-splitter states of separable inputs in Werner's sense are Wigner-positive.** The source,
Definition "Beam-splitter state" (Section 2.2, "The Husimi function"): "A beam-splitter state `σ`
is the single-mode output of a balanced beam-splitter acting on a separable state `ρ_sep`, i.e.
`σ = Tr₂[U_{1/2} ρ_sep U_{1/2}†]`"; caption of Figure 3: "Beam-splitter states are always Wigner
positive". The separable states `IsSeparable` lie in their closure `IsSeparableClosure`, and for
every `R` in the closure, `bsOutput R` is a Wigner-positive state. -/
def SeparableClosureBeamSplitterStatesWignerPositive : Prop :=
  (∀ R : ℕ × ℕ → ℕ × ℕ → ℂ, IsSeparable R → IsSeparableClosure R) ∧
  ∀ R : ℕ × ℕ → ℕ × ℕ → ℂ, IsSeparableClosure R → bsOutput R ∈ WignerPositive

/-- **Without the Fock-bounded hypothesis the answer is negative.** For `r ≠ 0`, the squeezed vacua
`S(r)|0⟩` and `S(-r)|0⟩` are unit vectors that are not Fock-bounded, and their beam-splitter state
is a Wigner-positive state that is not an extreme point of `D₊`. The source, Section 6
("Conclusion and open problems"): "We note that the answer is negative when the Fock-bounded
condition is removed, as can be seen by considering the beam-splitter state obtained from two
squeezed vacuum states of orthogonal quadratures." -/
def SqueezedVacuaNotExtreme : Prop :=
  ∀ r : ℝ, r ≠ 0 →
    HasSum (fun n => ‖squeezedVacuum r n‖ ^ 2) 1 ∧
    HasSum (fun n => ‖squeezedVacuum (-r) n‖ ^ 2) 1 ∧
    (∀ N : ℕ, ∃ n, N < n ∧ squeezedVacuum r n ≠ 0) ∧
    (∀ N : ℕ, ∃ n, N < n ∧ squeezedVacuum (-r) n ≠ 0) ∧
    beamSplitterStateL2 (squeezedVacuum r) (squeezedVacuum (-r)) ∈ WignerPositive ∧
    beamSplitterStateL2 (squeezedVacuum r) (squeezedVacuum (-r)) ∉
      Set.extremePoints ℝ WignerPositive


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

/-! ### The theorems of version 2

Each `sorry` below marks a statement to be proved; the proofs are the theorems of the same names in
`F17/MainMore.lean`, which `Solution.lean` imports. -/

namespace MainMore

/-- **The beam splitter is `exp(π/4 (a† b - a b†))`**, block by block with Mathlib's
`NormedSpace.exp`. -/
theorem beamSplitterIsExp : BeamSplitterIsExp := by
  sorry

/-- **The other beam-splitter conventions give the same state for the family**: the opposite
sign, keeping the other output mode and exchanging the inputs. -/
theorem beamSplitterConventions : BeamSplitterConventions := by
  sorry

/-- **The displacement operator is `exp(α a† - α* a)`** on Fock states. -/
theorem displacementIsExp : DisplacementIsExp := by
  sorry

/-- **The Wigner function is `(2/π) Tr[ρ Π(α)]`** for matrices of finite support, and
`D(α) (-1)^{a†a} D(α)† = D(2α) (-1)^{a†a}`. -/
theorem wignerIsTrace : WignerIsTrace := by
  sorry

/-- **States are density operators**: `IsState` describes exactly the density operators on
`ℓ²(ℕ)`. -/
theorem statesAreDensityOperators : StatesAreDensityOperators := by
  sorry

/-- **The Wigner function of every state is `(2/π) Tr[ρ Π(α)]`**: the series of `wigner`
converge, to the trace in every Hilbert basis. -/
theorem wignerIsTraceForStates : WignerIsTraceForStates := by
  sorry

/-- **Beam-splitter states of Fock-bounded pure states are Wigner-positive.** -/
theorem beamSplitterStatesWignerPositive : BeamSplitterStatesWignerPositive := by
  sorry

/-- **Beam-splitter states of square-summable inputs are Wigner-positive**: all unit vectors of
`ℓ²(ℕ)`. -/
theorem beamSplitterStatesWignerPositiveL2 : BeamSplitterStatesWignerPositiveL2 := by
  sorry

/-- **Beam-splitter states of separable inputs are Wigner-positive**: `Tr₂[U ρ_sep U†]` for every
finite or countable convex combination `ρ_sep` of product states. -/
theorem separableBeamSplitterStatesWignerPositive : SeparableBeamSplitterStatesWignerPositive := by
  sorry

/-- **Beam-splitter states of separable inputs in Werner's sense are Wigner-positive**, for
every two-mode input in the closure of the separable states for the truncated trace norm
`twoModeTraceNorm`. -/
theorem separableClosureBeamSplitterStatesWignerPositive :
    SeparableClosureBeamSplitterStatesWignerPositive := by
  sorry

/-- **Without the Fock-bounded hypothesis the answer is negative**: two squeezed vacua of
orthogonal quadratures give a Wigner-positive beam-splitter state that is not extreme. -/
theorem squeezedVacuaNotExtreme : SqueezedVacuaNotExtreme := by
  sorry

end MainMore

end F17
