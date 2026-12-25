# F17 · Fock-bounded beam-splitter states need not be extreme Wigner-positive states, proved in Lean

**Status: proved in Lean 4.37.1 with Mathlib v4.37.1, with Lean's module system.** Version 2 of
the package has 36 Lean files (34 modules in `lean/F17/`, plus [Challenge.lean](lean/Challenge.lean)
and [Solution.lean](lean/Solution.lean)) and 7,699 lines. It adds no axiom, and it has no
`native_decide` and no `sorry` outside the statement file Challenge.lean. Comparator compares 13
theorems: the two theorems of version 1, which answer the question, and the eleven theorems of
version 2, which prove that the definitions are the operators of the source paper and prove the
paper's other claims about beam-splitter states. `#print axioms` gives only `propext`,
`Classical.choice` and `Quot.sound` for all 13 and for fourteen others
([output/audit.txt](output/audit.txt)).

On 25 December 2026 a clean-room build of all 36 modules with warnings as errors (Challenge.lean
allowed only its 13 `sorry` warnings) and a kernel replay of all 36 with `leanchecker` 4.37.1
passed ([output/replay.txt](output/replay.txt)). `lake comparator` has not been run locally;
Palomar's mechanical verification runs it.

The answer is not new. The counterexample and the idea of the proof are due to The Omega Institute
(2026). Their pull request also reports a Lean proof, which leaves two reading steps unformalized.
This package proves the claim for Fock-basis matrix versions of the source paper's definitions,
with the paper's beam-splitter convention and the full set `D₊` of states of any Fock support, so
those two steps do not arise. Version 2 proves that these matrices are the paper's operators: the
closed formulas for `D(α)` and `U` are the operator exponentials, the matrices of `IsState` are
exactly the density operators, and the Wigner series is the trace `(2/π) Tr[ρ Π(α)]` for every
state; see [Modelling choices and caveats](#modelling-choices-and-caveats). Anthropic's Claude
(Claude Code agents) wrote the statements, the proofs and these documents under the direction of
Brett Kuprel; see [AI use](#ai-use). No human expert has reviewed the statements or the proofs.

## The question

Van Herstraeten, Davis, Dias, Prata, Cerf and Chabaud, "Extreme non-negative Wigner functions"
(arXiv:2512.14831v3), ask in Section 6, "Conclusion and open problems":

> for any two Fock-bounded pure states |ψ⟩, |φ⟩ is the beamsplitter state σ̂(ψ, φ) an extreme
> WPS?

Here are the terms:

* **WPS.** A Wigner-positive state is a single-mode state whose Wigner function is nonnegative
  everywhere. The Wigner function is `W(α) = (2/π) Tr[ρ Π(α)]`, with the displaced parity
  `Π(α) = D(α) (-1)^{a†a} D(α)†`. These states form a convex set `D₊`.
* **Fock-bounded pure state.** A finite superposition of Fock states.
* **Beam-splitter state.** `σ(ψ, φ) = Tr₂[U (|ψ⟩⟨ψ| ⊗ |φ⟩⟨φ|) U†]`, where
  `U = exp(π/4 (a†b - ab†))` is the balanced beam splitter. It is the state of the first output
  mode.

The paper proves that `σ(m, n)` is extreme when both inputs are Fock states (its Theorem 4). It
also notes that without the Fock-bounded hypothesis the answer is negative (two squeezed vacua of
orthogonal quadratures); version 2 proves this remark. The question is entry F17 of the
[Open Quantum Problems](https://openquantumproblems.com/p/F17) catalogue ("Open Problems in
Quantum Mechanics for AI Agents"), which lists the claim of The Omega Institute as a claimed
solution.

### Why the question matters

Negativity of the Wigner function is a necessary resource for quantum computational advantage
with continuous variables, and `D₊` is the set of states without it (source, Section 1). By
Hudson's theorem (R. L. Hudson, Rep. Math. Phys. 6, 249 (1974)) the pure states in `D₊` are
exactly the Gaussian states, but no comparable description of the mixed states in `D₊` is known
(A. Mandilara, E. Karpov and N. J. Cerf, "Extending Hudson's theorem to mixed quantum states",
Phys. Rev. A 79, 062302 (2009)). A companion paper by the same six authors ("Characterising the
sets of quantum states with non-negative Wigner function", arXiv:2512.14820) proves that `D₊` is
the trace-norm closed convex hull of its extreme points, so describing `D₊` comes down to
describing its extreme points.

Beam-splitter states were studied earlier by Van Herstraeten and Cerf ("Quantum Wigner entropy",
Phys. Rev. A 104, 042211 (2021)). They always lie in `D₊`: the source says so in the caption of
its Figure 3, and version 2 proves it for every separable input. Besides Theorem 4, the source
paper shows that in low Fock dimension the trajectories of beam-splitter states under its Vertigo
map give every extreme point. It then asks whether every Fock-bounded beam-splitter state is
extreme. The family of The Omega Institute shows that it is not, already for inputs supported on
`|0⟩` and `|2⟩`. Which Fock-bounded pairs give extreme points remains open.

The intended readers are researchers in continuous-variable quantum information and quantum
optics who study Wigner negativity and non-Gaussianity, and mathematical physicists working on
positivity in phase space.

## The result

All statements are in [lean/F17/Defs.lean](lean/F17/Defs.lean); Challenge.lean copies its
definitions byte for byte and adds the 13 theorems with `sorry`.

### Version 1: the answer

```lean
def BeamSplitterExtremality : Prop :=
  ∀ ψ χ : ℕ →₀ ℂ, IsFockBoundedPure ψ → IsFockBoundedPure χ →
    beamSplitterState ψ χ ∈ Set.extremePoints ℝ WignerPositive

def FamilyNotExtreme : Prop :=
  ∀ a : ℝ, 0 < a → IsFockBoundedPure (evenState a) ∧ IsFockBoundedPure (evenState (-a)) ∧
    beamSplitterState (evenState a) (evenState (-a)) ∈ WignerPositive ∧
    beamSplitterState (evenState a) (evenState (-a)) ∉ Set.extremePoints ℝ WignerPositive

theorem familyNotExtreme : FamilyNotExtreme
theorem beamSplitterExtremality_false : ¬ BeamSplitterExtremality
```

In words:

* **`familyNotExtreme`.** For every real `a > 0`, the vectors `(|0⟩ ± a|2⟩)/√(1+a²)` are
  Fock-bounded pure states. Their beam-splitter state `σ` is a Wigner-positive state, but not an
  extreme point of `D₊`.
* **`beamSplitterExtremality_false`.** The answer to the question is no. This is
  `familyNotExtreme` at `a = 1/2`.

Quote `familyNotExtreme`, not `beamSplitterExtremality_false` alone. The negation alone would also
hold if some beam-splitter state were not Wigner-positive; `familyNotExtreme` proves `σ ∈ D₊`.
(Version 2 also proves that every beam-splitter state is in `D₊`.)

Outside the comparison, [lean/F17/Main.lean](lean/F17/Main.lean) also proves two variants:

* **`familyMidpoint`.** `σ = (ρ₁ + ρ₂)/2` for two distinct `ρ₁, ρ₂ ∈ D₊`, both supported on the
  Fock levels 0 to 4.
* **`beamSplitterExtremality_false_midpoints`.** The negative answer with the paper's own
  definition of extreme points, by midpoints, without using convexity.

### Version 2: the definitions are the paper's, and the paper's other claims

Version 2 adds eleven theorems in the namespace `F17.MainMore`, proved in
[lean/F17/MainMore.lean](lean/F17/MainMore.lean). Their statements are at the end of Defs.lean,
under the heading "Version 2 of the package". Before packaging, a separate AI agent reviewed them
against the source paper in three rounds (final verdict: faithful). Comparator checks all
eleven.

The first six connect the definitions of version 1 with the operators of the paper:

* **`beamSplitterIsExp`.** `beamSplitter` is the matrix of `U = exp(π/4 (a†b - ab†))`, the paper's
  `U_η = exp(θ(a†b - ab†))` at `η = cos²θ = 1/2` (Section 2.2). The generator `bsGenerator`, built
  from the ladder matrices `annihilation` and `creation`, keeps the total photon number: its
  matrix elements between different totals vanish. So `U` is the direct sum of the matrix
  exponentials of its finite blocks `bsBlock N`, and Mathlib's `NormedSpace.exp ((π/4) • bsBlock N)`
  has the entries of `beamSplitter`.
* **`beamSplitterConventions`.** For the family, the other conventions give the same state. The
  closed formula `beamSplitterNeg` is the block exponential of `exp(-π/4 (a†b - ab†))` and equals
  `(-1)^{k+n} beamSplitter`, the parity on the second mode (the convention of the pull request's
  repository). For every real `a`, either sign of the beam splitter, either order of the two
  inputs `(|0⟩ ± a|2⟩)/√(1+a²)` and either output mode kept (`keepFirst`, `keepSecond`) give
  `beamSplitterState (evenState a) (evenState (-a))`: all eight combinations.
* **`displacementIsExp`.** `displacement α` is the matrix of `D(α) = exp(α a† - α* a)` on Fock
  states: for all `m, n` the series `∑ₖ ⟨m|(α a† - α* a)^k|n⟩ / k!` of the matrix powers
  (`dispGeneratorPow`, finite sums) converges to `displacement α m n`.
* **`wignerIsTrace`.** The displaced parity `Π(α) = D(α) (-1)^{a†a} D(α)†` (`displacedParity`, a
  convergent matrix product) is `D(2α) (-1)^{a†a}`, and for every matrix `ρ` of finite support
  `wigner ρ α = (2/π) Tr[ρ Π(α)]`, a finite sum: the paper's definition (Section 2.1).
* **`statesAreDensityOperators`.** A matrix satisfies `IsState` exactly when it is the matrix
  `⟨m|T|n⟩` of a density operator `T` on `ℓ²(ℕ)`, and `T` is unique. Mathlib has no trace-class
  operators, so a density operator (`IsDensityOperator`) is a positive operator with
  `∑ₙ ⟨bₙ, T bₙ⟩ = 1` in every Hilbert basis `b`. For a positive operator this sum is the same in
  every basis, finite exactly when `T` is trace class, and then equal to its trace.
* **`wignerIsTraceForStates`.** For every state, also of infinite Fock support, the two series of
  `wigner ρ α` converge; there are unitary operators with the matrices of `D(α)` and of
  `(-1)^{a†a}`; and for any bounded operators `D`, `P` with these matrices and the density
  operator `T` of the state, `∑ₙ (2/π) ⟨bₙ, T D P D† bₙ⟩ = wigner ρ α` in every Hilbert basis `b`.
  So `wigner ρ α` is the paper's `(2/π) Tr[ρ Π(α)]`, and `WignerPositive` is the paper's `D₊`.

The other five prove two further claims of the paper:

* **`beamSplitterStatesWignerPositive`.** Every beam-splitter state of two Fock-bounded pure states
  is Wigner-positive. The paper, caption of Figure 3: "Beam-splitter states are always Wigner
  positive"; Section 3.1: their Wigner function "corresponds to the absolute square of a cross
  Wigner function".
* **`beamSplitterStatesWignerPositiveL2`.** The same for all unit vectors of `ℓ²(ℕ)`, of finite or
  infinite Fock support, with `beamSplitterStateL2`, the beam-splitter state of square-summable
  inputs. On finitely supported inputs it is `beamSplitterState`.
* **`separableBeamSplitterStatesWignerPositive`.** The same for the paper's definition of a
  beam-splitter state (Section 2.2, Definition "Beam-splitter state"): `σ = Tr₂[U ρ_sep U†]`
  (`bsOutput`) for every separable two-mode state `ρ_sep` that is a finite or countable convex
  combination of product states `ρ_A ⊗ ρ_B` (`IsSeparable`; the factors may be mixed). For a
  product of pure states `bsOutput` is `beamSplitterStateL2`.
* **`separableClosureBeamSplitterStatesWignerPositive`.** The same for every separable state in
  Werner's sense, as explained below. The theorem also proves that `IsSeparable` states lie in
  this closure.
* **`squeezedVacuaNotExtreme`.** Without the Fock-bounded hypothesis the answer is negative. For
  every `r ≠ 0`, the squeezed vacua `S(r)|0⟩` and `S(-r)|0⟩` (`squeezedVacuum`, the closed formula
  `⟨2p|S(r)|0⟩ = (cosh r)^{-1/2} (-tanh r)^p √((2p)!)/(2^p p!)`, zero on odd levels) are unit
  vectors with infinitely many nonzero amplitudes, and their beam-splitter state
  `beamSplitterStateL2` is Wigner-positive but not an extreme point of `D₊`. The paper, Section 6:
  "the answer is negative when the Fock-bounded condition is removed, as can be seen by
  considering the beam-splitter state obtained from two squeezed vacuum states of orthogonal
  quadratures".

**The trace-norm closure.** Werner defines the separable states of an infinite-dimensional system
as the trace-norm closure of the convex hull of the product states. Mathlib has no trace-class
operators, so the statement uses a truncated trace norm:

* `truncTwoMode X N` is the finite block `P_N X P_N` of a two-mode matrix `X` on the levels
  `|j, k⟩` with `j + k ≤ N` (`photonBlock N`);
* `matTraceNorm` is the trace norm of a finite matrix, the sum of its singular values (Mathlib's
  `LinearMap.singularValues`), that is `Tr √(A†A)`;
* `twoModeTraceNorm X = sup_N ‖P_N X P_N‖₁`, in `[0, ∞]`;
* `IsSeparableClosure R`: `R` is a two-mode state (`IsTwoModeState`), and for every `ε > 0` some
  `R'` with `IsSeparable R'` has `twoModeTraceNorm (R - R') < ε`.

Compressing by a projection does not increase the trace norm, so `twoModeTraceNorm X` never
exceeds the usual trace norm `Tr √(X†X)`. A state within `ε` of a separable state in the usual
trace norm is therefore within `ε` in `twoModeTraceNorm`: Werner's closure is contained in
`IsSeparableClosure`, and the theorem covers every separable state in Werner's sense. For a
trace-class `X`, `P_N X P_N → X` in trace norm, so the two norms agree on differences of states
and the two closures are equal. These comparisons of `twoModeTraceNorm` with `Tr √(X†X)` are a
reading step, not Lean statements: without trace-class operators in Mathlib there is no
`Tr √(X†X)` of an infinite matrix to compare with. Lean proves that `twoModeTraceNorm R = 1` for
every two-mode state `R` (`twoModeTraceNorm_of_isTwoModeState`), as for the usual trace norm, so
the norm is not degenerate. The proof of the theorem uses only `twoModeTraceNorm`: Wigner values of
outputs differ by at most `(2/π) twoModeTraceNorm (R - R')`, so positivity passes to the limit.

## The definitions, compared with the source paper

Operators on the Fock space `ℓ²(ℕ)` are given by their matrix elements `ρ m n = ⟨m|ρ|n⟩`. On `ℂ`,
`0 ≤ z` means that `z` is real and nonnegative.

* **States.** `IsState ρ`: `ρ` is positive semidefinite on finitely supported vectors, and its
  diagonal sums to 1 (`HasSum`). These are exactly the matrices of the density operators on
  `ℓ²(ℕ)` (`statesAreDensityOperators`, version 2).
* **Displacement operator `D(α) = exp(α a† - α* a)`.**
  * `displacement α m n` is the closed formula
    `e^{-|α|²/2} Σ_{k ≤ min(m,n)} √(m! n!)/(k! (m-k)! (n-k)!) α^{m-k} (-α*)^{n-k}`.
  * `eq_displacement_iff` proves that it is the only matrix with `⟨0|D|0⟩ = e^{-|α|²/2}`,
    `a D = D (a + α)` and `D a† = (a† - α*) D`.
  * `displacement_orthonormal` proves that its columns are orthonormal.
  * `displacementIsExp` (version 2) proves that it is the exponential series of `α a† - α* a` on
    Fock states.
* **Wigner function.**
  * `wigner ρ α = 2 / π * ∑' m, ∑' n, ρ m n * (displacement (2 * α) n m * (-1) ^ m)` is the
    Fock series of `(2/π) Tr[ρ Π(α)]`, using `Π(α) = D(2α) (-1)^{a†a}`.
  * `IsState.summable_wigner_inner` and `IsState.summable_wigner_outer` prove that the inner and
    outer series converge absolutely for every state, and `IsState.hasSum_wigner` that
    `wigner ρ α` is their sum, so no default value of `tsum` enters.
  * `wigner_ketBra_eq_source` proves that on `|m⟩⟨n|` it is the paper's Laguerre formula
    (Appendix A).
  * `wignerIsTrace` and `wignerIsTraceForStates` (version 2) prove
    `D(α) (-1)^{a†a} D(α)† = D(2α) (-1)^{a†a}` and that the series is the trace `(2/π) Tr[ρ Π(α)]`,
    for matrices of finite support and for every state.
* **`D₊`.** `WignerPositive = {ρ | IsState ρ ∧ ∀ α, 0 ≤ wigner ρ α}`. It contains `|0⟩⟨0|` but
  not `|1⟩⟨1|` (`vacuum_wignerPositive`, `onePhoton_not_wignerPositive`), and it is convex
  (`convex_wignerPositive`).
* **Pure states with finite Fock support.** `IsFockBoundedPure ψ` for `ψ : ℕ →₀ ℂ`: a normalized
  finitely supported vector, `Σ |ψ n|² = 1`.
* **Balanced beam splitter.**
  * `beamSplitter j k m n = ⟨m, n|U|j, k⟩` (the input indices come first) is
    `√(m! n!/(j! k!)) / √2^{j+k}` times the coefficient of `X^m` in `(X - 1)^j (X + 1)^k` when
    `m + n = j + k`, and `0` otherwise.
  * `eq_beamSplitter_iff` proves that it is the only matrix with `U|0,0⟩ = |0,0⟩`,
    `U a† = ((a† - b†)/√2) U` and `U b† = ((a† + b†)/√2) U`, the relations of
    `exp(π/4 (a†b - ab†))`.
  * `beamSplitterIsExp` (version 2) proves that it is `exp(π/4 (a†b - ab†))`, block by block.
  * Spot checks: `⟨1,1|U|0,2⟩ = 1/√2`, and `⟨1,1|U|1,1⟩ = 0` (Hong–Ou–Mandel).
* **Beam-splitter state.**
  * `outputAmplitude ψ χ m n = ⟨m, n|U (ψ ⊗ χ)⟩`.
  * `beamSplitterState ψ χ m m' = ∑' n, outputAmplitude ψ χ m n * star (outputAmplitude ψ χ m' n)`.
  * It keeps the first output mode and traces out the second, as in the paper.
  * Version 2 adds `beamSplitterStateL2` for square-summable inputs and `bsOutput R`, the paper's
    `Tr₂[U R U†]` for a two-mode state `R`.
* **Extreme point.**
  * `Set.extremePoints ℝ WignerPositive` is Mathlib's notion, defined by open segments.
  * `mem_extremePoints_iff_midpoint` proves that on `D₊` it agrees with the paper's definition: if
    `σ = (ρ₁ + ρ₂)/2` with `ρ₁, ρ₂ ∈ D₊`, then `ρ₁ = ρ₂ = σ`.
* **The question and the claim.**
  * `BeamSplitterExtremality` is the question.
  * `evenState a = (|0⟩ + a|2⟩)/√(1+a²)`.
  * `FamilyNotExtreme` is the claim of The Omega Institute.
* **Two-mode states and separability (version 2).** `IsTwoModeState` is `IsState` on pairs of
  photon numbers, `productState` is `ρ_A ⊗ ρ_B`, `pureState ψ` is `|ψ⟩⟨ψ|`, and `IsSeparable` and
  `IsSeparableClosure` are described above.

## Modelling choices and caveats

These points come from the statement reviews, the audit and later AI reviews of this package:

1. **States.** States are infinite matrices in the Fock basis. Version 2 proves that they are
   exactly the density operators (`statesAreDensityOperators`), with the trace-one condition
   stated as `∑ₙ ⟨bₙ, T bₙ⟩ = 1` in every Hilbert basis, since Mathlib has no trace-class operators.
2. **Displacement operator and beam splitter.** Both are closed formulas, characterized by their
   vacuum elements and ladder relations (version 1). Version 2 proves that they are the operator
   exponentials: the beam splitter block by block with Mathlib's matrix exponential
   (`beamSplitterIsExp`), and the displacement operator as the sum of the exponential series on
   every Fock state (`displacementIsExp`). Passing from the latter to the unitary group generated
   by the closure of `α a† - α* a` uses the standard fact that Fock states are analytic vectors of
   the generator; this step is not stated in Lean.
3. **Wigner function.** The Wigner function is the Fock-basis series of
   `(2/π) Tr[ρ D(α) (-1)^{a†a} D(α)†]`. Its convergence and the agreement with the paper's formula
   on `|m⟩⟨n|` are proved (version 1), and version 2 proves that the series is the trace, for
   every state (`wignerIsTraceForStates`). The series `wigner` is defined for every matrix, but
   its identification with the trace is proved for states and for matrices of finite support.
   The paper's quasi-states (trace-class operators that are not positive) are not used by `D₊` or
   by the question.
4. **Extreme points.** The Mathlib definition and the paper's agree on `D₊`, and this is proved.
5. **Beam-splitter convention.** The convention is the paper's. For the family, version 2 proves
   that the opposite sign, keeping the other output mode, or exchanging the inputs gives the same
   state (`beamSplitterConventions`). The proof: write `G = a†b - ab†` and `P_b = (-1)^{b†b}`.
   * `exp(-π/4 G) = P_b exp(π/4 G) P_b`, and `P_b` fixes both inputs, which have even Fock
     support, and does not change the partial trace over the second mode.
   * Exchanging the inputs replaces `a` by `-a`, which multiplies the amplitude at `(m, n)` by
     `(-1)^m`; this fixes `σ`, whose nonzero entries are between levels of the same parity.
   * The output amplitudes are symmetric in the two modes, so keeping the second mode gives the
     same state.

   For the question itself the convention does not matter either: `σ₋(ψ, χ) = σ₊(ψ, P χ)` and the
   parity `P` maps Fock-bounded pure states to Fock-bounded pure states, so both signs give the
   same set of beam-splitter states. This remark is not stated in Lean. The pull request uses its
   repository's beam splitter, which differs by the parity on the second mode, and leaves the
   correspondence unformalized. Here no correspondence is needed.
6. **Membership in `D₊`.** `familyNotExtreme` proves it for the family, and version 2 proves it for
   every beam-splitter state: Fock-bounded, square-summable and separable inputs, the last also
   in Werner's closure.
7. **Full `D₊`.** `D₊` is the set of all Wigner-positive states, of any Fock support. The pull
   request works with matrices cut off at a Fock level and leaves the passage to the full set
   unformalized. Here no such step is needed.
8. **The perturbation size.** The proof uses `ε = a⁶/(100(1+a²)²)`, which the statement reviewer
   proposed. This affects only the proof, not the statement.
   * This project's original proof plan (not the pull request) had the bounds `ε ≤ T²/16` and
     `2ε ≤ a²/4`, with `T = 1 + a²`.
   * These bounds keep the Wigner functions nonnegative, but not the positivity of the `{0, 4}`
     block of the states when `a` is small: `ε` has to shrink like `a⁶`. For example,
     `ε = a⁴/1000` fails at `a = 1/20`.
9. **Separable inputs.** `IsSeparable` takes countable convex combinations of product states,
   converging entry by entry. Each term has trace norm `wᵢ`, so the series also converges in trace
   norm, and `IsSeparable` describes the countable convex combinations of product states. Werner's
   closure, which can be larger, is covered by
   `separableClosureBeamSplitterStatesWignerPositive`, with the truncated trace norm explained
   [above](#version-2-the-definitions-are-the-papers-and-the-papers-other-claims).
10. **Squeezed vacua.** `squeezedVacuum r` is the closed formula for `S(r)|0⟩`,
    `S(r) = exp(r (a² - a†²)/2)`; Lean does not derive it from the exponential (the statement
    reviewer checked it numerically against the matrix exponential). The theorem does not depend
    on the name: it exhibits two explicit unit vectors of infinite Fock support whose beam-splitter
    state is Wigner-positive and not extreme. `S(r)|0⟩` is squeezed in one quadrature and
    `S(-r)|0⟩` in the orthogonal one.
11. **Scope.** The package answers the yes/no question, proves that its states, displacement
    operator, beam splitter and Wigner function are those of the paper, and proves the paper's two
    claims about beam-splitter states (they are always Wigner-positive, and without the
    Fock-bounded hypothesis the answer is negative). Which Fock-bounded pairs give extreme points
    remains open.
12. **What the answer depends on.** The proof exhibits `σ` as the midpoint of two distinct states
    of `D₊` (`familyMidpoint`), and `σ` and both states are matrices on the levels 0 to 4. On
    matrices of finite support, `IsState` is ordinary positive semidefiniteness with trace 1, and
    `wigner` is the paper's expansion in its Laguerre formulas (`wigner_eq_sum_ketBra`,
    `wigner_ketBra_eq_source`). The closed beam-splitter formula, which determines `σ`, is
    `exp(π/4 (a†b - ab†))` (`beamSplitterIsExp`). So the conclusion holds for the paper's own
    objects.

## How the proof goes

### Version 1

Write `T = 1 + a²` and let `σ` be the beam-splitter state of `(|0⟩ ± a|2⟩)/√T`.

1. **The state after the beam splitter** ([Output.lean](lean/F17/Output.lean)).
   * The output amplitudes, times `T`, are `1` at `(0,0)`, `-√2 a` at `(1,1)`, `a²/2` at `(2,2)`,
     `-(√6/4) a²` at `(4,0)` and at `(0,4)`, and `0` elsewhere (`outputAmplitude_family`).
   * Tracing out the second mode gives `σ = S/T²` (`beamSplitterState_family`), with
     `S₀₀ = 1 + 3a⁴/8`, `S₁₁ = 2a²`, `S₂₂ = a⁴/4`, `S₄₄ = 3a⁴/8` and `S₀₄ = S₄₀ = -(√6/4) a²`.
   * All the states of the proof are supported on the levels 0, 1, 2 and 4, with off-diagonal
     entries only between 0 and 4 (`blockMat`).
2. **Wigner functions and positivity on these levels** ([Wigner.lean](lean/F17/Wigner.lean)).
   * For such matrices every series is a finite sum.
   * With `z = 2α = u + iv`, the Wigner function is `(2/π) e^{-|z|²/2}` times an explicit
     polynomial in `u` and `v` (`wigner_blockMat`).
   * The matrix is a state when `p₀ > 0`, `p₁, p₂ ≥ 0`, `6y² ≤ p₀ p₄` (the `{0, 4}` block, whose
     off-diagonal entry is `√6 y`) and the trace is 1 (`isState_blockMat`).
3. **The two states around `σ`** ([Perturbation.lean](lean/F17/Perturbation.lean)).
   * Let `H = 2|0⟩⟨0| + 4|1⟩⟨1| + 2|2⟩⟨2| - √6 (|0⟩⟨4| + |4⟩⟨0|)`, of trace 8.
   * With `r = u² + v²` and `q = 1 - r + r²/8`, the Wigner polynomials of `S` and `H` are
     `(1 - a² q)² + (a²/2)(2uv)²` and `2 (2uv)²` (`wignerPoly_pert`).
   * The operators `pert a e = σ + e (H - 8σ)/T²` have trace 1 and lie on a line through
     `σ = pert a 0` (`pert_midpoint`).
   * For `a > 0` and `|e| ≤ a⁶/(100 T²)` they are Wigner-positive states (`pert_mem`).
   * For `e > 0`, `pert a e ≠ pert a (-e)`, because their `(4,4)` entries differ (`pert_ne`).
4. **Conclusion** ([Main.lean](lean/F17/Main.lean)).
   * With `ε = a⁶/(100 T²)`, the states `ρ₁ = pert a ε` and `ρ₂ = pert a (-ε)` give
     `familyMidpoint`.
   * A midpoint of two distinct points of a set is not an extreme point
     (`notMem_extremePoints_of_midpoint`). This gives `familyNotExtreme`.
   * `a = 1/2` then gives `beamSplitterExtremality_false`.

The check modules of version 1 test the definitions; the proof of the two theorems does not use
them.

* [CheckDisplacement.lean](lean/F17/CheckDisplacement.lean): the vacuum element and the two ladder
  relations of `displacement`, and that they determine it.
* [CheckBeamSplitter.lean](lean/F17/CheckBeamSplitter.lean): the same for `beamSplitter`, and the
  two spot checks.
* [CheckColumns.lean](lean/F17/CheckColumns.lean): the columns of `displacement β` are
  square-summable and orthonormal, with Bessel's inequality.
* [CheckConvex.lean](lean/F17/CheckConvex.lean): the Wigner series of every state converges
  absolutely.
  * The bound is the trace of the state. The finite blocks of `ρ` factor as `Bᴴ B`, and Bessel's
    inequality applies to the columns of `D`.
  * Hence `wigner` is affine on states, `D₊` is convex, and Mathlib's extreme points of `D₊` are
    the paper's.
* [CheckWigner.lean](lean/F17/CheckWigner.lean): the Wigner function of `|m⟩⟨n|` is the paper's
  Laguerre formula; `|0⟩⟨0| ∈ D₊`, and `|1⟩⟨1| ∉ D₊` because `W(0) = -2/π`.
* [Checks.lean](lean/F17/Checks.lean): `eq_displacement_iff`, `eq_beamSplitter_iff` and
  `wigner_ketBra_eq_source`, stated in one place.

### Version 2

* **The beam splitter** ([MoreBeamSplitter.lean](lean/F17/MoreBeamSplitter.lean)). For real `t` the
  closed form `rotMat N t` (the coefficients of `(X cos t - sin t)^l (X sin t + cos t)^(N-l)`)
  satisfies `rotMat N 0 = 1` and `d/dt rotMat N t = rotMat N t · G`, with derivatives taken
  coefficientwise in the polynomials. So `rotMat N t · exp(-tG)` is constant and
  `rotMat N t = exp(tG)` (`rotMat_eq_exp`); `t = π/4` gives `beamSplitter`, `t = -π/4` gives
  `beamSplitterNeg`. [MoreUnitary.lean](lean/F17/MoreUnitary.lean) deduces that the beam splitter
  is orthogonal and its annihilation relations.
* **The conventions** ([MoreConventions.lean](lean/F17/MoreConventions.lean)). The other conventions
  change the amplitudes of the family only by signs `(-1)^m` or `(-1)^n`, which do not change the
  reduced states, and the amplitudes are symmetric in `m` and `n`.
* **The displacement operator** ([MoreDisplacement.lean](lean/F17/MoreDisplacement.lean)). The
  matrix elements of `D(tα)` are entire in `t` and satisfy `d/dt D(tα) = A D(tα)` with
  `A = α a† - α* a`, so their `k`-th derivatives at `0` are `⟨m|A^k|n⟩`; the Taylor series at
  `t = 1` gives `displacementIsExp`.
* **The Wigner function as a trace** ([MoreWigner.lean](lean/F17/MoreWigner.lean),
  [MoreOperators.lean](lean/F17/MoreOperators.lean), [MoreTrace.lean](lean/F17/MoreTrace.lean)).
  `D(α) D(α) = D(2α)` because the product has the vacuum value and ladder relations of `D(2α)`;
  with `D(α)† = (-1)^{a†a} D(α) (-1)^{a†a}` this gives `Π(α) = D(2α) (-1)^{a†a}`. The orthonormal
  rows and columns of `displacement β` give a unitary operator with this matrix. For a positive
  operator `T` with finite trace and a bounded `B`, `∑ₙ ⟨bₙ, T B bₙ⟩` is the same in every Hilbert
  basis (with `S = √T`, two Hilbert–Schmidt operators and an exchange of absolutely convergent
  sums), and in the Fock basis it is the series of `wigner`.
* **Density operators** ([MoreDensity.lean](lean/F17/MoreDensity.lean)). A matrix with `IsState`
  satisfies `|ρ m n|² ≤ ρ m m ρ n n`, so it defines a bounded operator, positive by density of the
  finitely supported vectors; the trace in every basis is computed with `√T` and Parseval's
  identity; a bounded operator is determined by its matrix.
* **Beam-splitter states are Wigner-positive** ([MoreBSPositive.lean](lean/F17/MoreBSPositive.lean)).
  For Fock-bounded inputs `σ` is a state, and its Wigner function is
  `(2/π) |⟨ψ| D(√2 α) (-1)^{a†a} |χ⟩|²` (`wigner_beamSplitterState`), the paper's "absolute square
  of a cross Wigner function": both sides satisfy the same recursions in the input levels, from
  the ladder relations of `U` and of `Π(α)`, and agree at the vacuum.
* **Square-summable and separable inputs** ([MoreMixture.lean](lean/F17/MoreMixture.lean),
  [MoreBSL2.lean](lean/F17/MoreBSL2.lean), [MoreSeparable.lean](lean/F17/MoreSeparable.lean)). The
  output state of square-summable inputs is a countable mixture of vectors, and its Wigner function
  is continuous in the inputs; truncating the inputs to finitely many levels reduces it to the
  Fock-bounded case. Every state is a countable mixture of vectors (`aₗ = √T |l⟩`), so a separable
  state is a countable mixture of product vectors, and the output is a mixture of Wigner-positive
  outputs.
* **Werner's closure** ([MoreTwoMode.lean](lean/F17/MoreTwoMode.lean),
  [MoreTwoModeTrace.lean](lean/F17/MoreTwoModeTrace.lean),
  [MoreTraceNorm.lean](lean/F17/MoreTraceNorm.lean),
  [MoreTraceNormState.lean](lean/F17/MoreTraceNormState.lean),
  [MoreClosure.lean](lean/F17/MoreClosure.lean)). Every two-mode state is a countable mixture of
  two-mode vectors. The Wigner function of `Tr₂[U R U†]` is the limit of the truncated traces
  `Tr[P_N R P_N G]` with `G = U† (Π(α) ⊗ 1) U` (dominated convergence), and `|Tr[G X]| ≤ ‖X‖₁` for
  a contraction `G` and a finite matrix `X`. Hence
  `|W_{Tr₂[U R U†]}(α) - W_{Tr₂[U R' U†]}(α)| ≤ (2/π) twoModeTraceNorm (R - R')`
  (`norm_wigner_sub_le`), and Wigner positivity passes from separable `R'` to their limits.
* **Squeezed vacua** ([MoreSqueezedNorm.lean](lean/F17/MoreSqueezedNorm.lean),
  [MoreSqueezedOutput.lean](lean/F17/MoreSqueezedOutput.lean),
  [MoreThermal.lean](lean/F17/MoreThermal.lean), [MoreSqueezed.lean](lean/F17/MoreSqueezed.lean)).
  The squeezed vacua have norm one by the binomial series `∑ binom(2p, p) (x/4)^p = (1-x)^{-1/2}`.
  The beam splitter maps them to the two-mode squeezed vacuum, with amplitudes
  `δ_{mn} tanh^m r / cosh r` (the polynomial identity `((X+1)² - (X-1)²)^M = (4X)^M`), so `σ` is the
  thermal state with weights `(1 - s) s^m`, `s = tanh² r`. Its Wigner function is a Gaussian, by
  the generating function of the Laguerre polynomials. The states `σ ± ε (|0⟩⟨0| - |1⟩⟨1|)` with
  `ε = (1 - s) s / (2 (1 + s)²)` are still Wigner-positive, so `σ` is not extreme.

## Files

| File | Lines | Content |
|---|---|---|
| [F17/Defs.lean](lean/F17/Defs.lean) | 449 | the definitions and the statements, of version 1 and then of version 2 |
| [F17/Output.lean](lean/F17/Output.lean) | 230 | the beam-splitter state of the family |
| [F17/Wigner.lean](lean/F17/Wigner.lean) | 172 | Wigner functions and states on the levels 0, 1, 2, 4 |
| [F17/Perturbation.lean](lean/F17/Perturbation.lean) | 163 | the two Wigner-positive states around `σ` |
| [F17/Main.lean](lean/F17/Main.lean) | 104 | `familyMidpoint`, `familyNotExtreme`, `beamSplitterExtremality_false` |
| [F17/CheckDisplacement.lean](lean/F17/CheckDisplacement.lean) | 198 | ladder relations of the displacement operator |
| [F17/CheckBeamSplitter.lean](lean/F17/CheckBeamSplitter.lean) | 225 | relations of the beam splitter |
| [F17/CheckColumns.lean](lean/F17/CheckColumns.lean) | 227 | orthonormal columns, Bessel's inequality |
| [F17/CheckConvex.lean](lean/F17/CheckConvex.lean) | 262 | convergence of the Wigner series, convexity of `D₊` |
| [F17/CheckWigner.lean](lean/F17/CheckWigner.lean) | 170 | the paper's Laguerre formula; the vacuum and the one-photon state |
| [F17/Checks.lean](lean/F17/Checks.lean) | 76 | summary of the checks |
| [F17/DefsMore.lean](lean/F17/DefsMore.lean) | 16 | re-exports Defs for the proofs of version 2 |
| [F17/MoreBeamSplitter.lean](lean/F17/MoreBeamSplitter.lean) | 377 | the beam splitter is the block exponential |
| [F17/MoreConventions.lean](lean/F17/MoreConventions.lean) | 172 | other conventions, for the family |
| [F17/MoreDisplacement.lean](lean/F17/MoreDisplacement.lean) | 267 | the displacement operator is the exponential series |
| [F17/MoreWigner.lean](lean/F17/MoreWigner.lean) | 146 | `D(α)² = D(2α)`, the displaced parity, finite support |
| [F17/MoreDensity.lean](lean/F17/MoreDensity.lean) | 258 | `IsState` describes the density operators |
| [F17/MoreUnitary.lean](lean/F17/MoreUnitary.lean) | 148 | the beam splitter is orthogonal |
| [F17/MoreBSPositive.lean](lean/F17/MoreBSPositive.lean) | 733 | Wigner function of beam-splitter states of Fock-bounded inputs |
| [F17/MoreOperators.lean](lean/F17/MoreOperators.lean) | 185 | `D(α)` and the parity as unitary operators |
| [F17/MoreMixture.lean](lean/F17/MoreMixture.lean) | 167 | countable mixtures of vectors and their Wigner functions |
| [F17/MoreTrace.lean](lean/F17/MoreTrace.lean) | 179 | the Wigner function of every state is the trace |
| [F17/MoreBSL2.lean](lean/F17/MoreBSL2.lean) | 349 | square-summable inputs |
| [F17/MoreSeparable.lean](lean/F17/MoreSeparable.lean) | 190 | countable convex combinations of product states |
| [F17/MoreTwoMode.lean](lean/F17/MoreTwoMode.lean) | 349 | the beam splitter on two-mode vectors and states |
| [F17/MoreTwoModeTrace.lean](lean/F17/MoreTwoModeTrace.lean) | 237 | the output Wigner function as a limit of truncated traces |
| [F17/MoreTraceNorm.lean](lean/F17/MoreTraceNorm.lean) | 119 | truncated traces bounded by the trace norm |
| [F17/MoreTraceNormState.lean](lean/F17/MoreTraceNormState.lean) | 153 | `twoModeTraceNorm` of a two-mode state is 1 |
| [F17/MoreClosure.lean](lean/F17/MoreClosure.lean) | 85 | Werner's closure of the separable states |
| [F17/MoreSqueezedNorm.lean](lean/F17/MoreSqueezedNorm.lean) | 120 | the squeezed vacua are unit vectors of infinite support |
| [F17/MoreSqueezedOutput.lean](lean/F17/MoreSqueezedOutput.lean) | 195 | the beam-splitter output of two squeezed vacua |
| [F17/MoreThermal.lean](lean/F17/MoreThermal.lean) | 158 | diagonal states; the Wigner function of a thermal state |
| [F17/MoreSqueezed.lean](lean/F17/MoreSqueezed.lean) | 191 | the thermal output is not extreme |
| [F17/MainMore.lean](lean/F17/MainMore.lean) | 86 | the eleven theorems of version 2 |
| [Challenge.lean](lean/Challenge.lean) | 528 | the definitions of Defs and the 13 theorems, with `sorry` |
| [Solution.lean](lean/Solution.lean) | 15 | imports Main and MainMore, which prove the 13 theorems |

## How to check

Start by reading [lean/Challenge.lean](lean/Challenge.lean). Its 528 lines import only Mathlib and
contain the definitions and the 13 statements, with `sorry`.

With Lake, using Lean 4.37.1 (through [elan](https://github.com/leanprover/elan); the file
`lean/lean-toolchain` selects it), run in `lean/`:

```sh
lake exe cache get
lake build
lake comparator
```

These commands do the following:

* `lake exe cache get` downloads the compiled Mathlib at the revision pinned by
  `lake-manifest.json` (tag v4.37.1, commit `58f6e1ab`).
* `lake build` builds every module: the default targets are the library `F17`, `Challenge` and
  `Solution`.
* `lake comparator`, configured by [lean/comparator.json](lean/comparator.json), checks that the
  13 theorems of Challenge.lean are proved in Solution.lean, with the same statements and the
  same definitions, using only `propext`, `Classical.choice` and `Quot.sound`.
* Palomar runs the same Comparator check and requires every exported proof to pass Lean's kernel
  and con-ron, an independent second kernel; NanoDa replays it as an advisory check.

These three Lake commands have not been run locally at Lean 4.37.1. The checks recorded below were
run instead, without Lake.

Without Lake, [lean/build.sh](lean/build.sh) uses plain `lean` against a prebuilt Mathlib v4.37.1:

* It compiles every module with warnings as errors. Challenge.lean is compiled without that flag,
  and the script fails on any message there other than its 13 "declaration uses `sorry`"
  warnings.
* It prints the axioms of the 13 compared theorems and of fourteen others, and fails on any axiom
  other than the three standard ones.
* It replays every module in the kernel with `leanchecker`.

Set `LEAN` to a Lean 4.37.1 binary and `PKG` to a directory of lake packages built at the
manifest's revisions. The default paths are those of the author's machine.

Two records in `output/` give the checks of version 2, run on 25 December 2026:

* [output/audit.txt](output/audit.txt): the compilation of every module with warnings as errors
  (Challenge.lean with only its 13 `sorry` warnings), and the `#check` and `#print axioms` lines
  of build.sh for the 13 compared theorems and fourteen others.
* [output/replay.txt](output/replay.txt), a clean-room run on a fresh copy of the 36 Lean files of
  this repository (their SHA-256 hashes are listed there): a scan for forbidden constructs, the
  compilation of every module with warnings as errors (Challenge.lean with only its 13 `sorry`
  warnings), the axioms of the 13 compared theorems, and the kernel replay of all 36 modules with
  `leanchecker` 4.37.1. Every step passed.

Wrapper scripts produced both records, calling the same Lean 4.37.1 binary with the same flags as
build.sh; they are not the output of build.sh. Neither contains a Comparator run. Before
packaging, a script also printed every definition of Defs.lean and of Challenge.lean with
`set_option pp.all true` and compared the two outputs, including the names of the auxiliary
proofs inside definitions, which Comparator compares: they are identical.

## Credits

* **The counterexample.** The family `(|0⟩ ± a|2⟩)/√(1+a²)`, `a > 0`, and the idea of the proof
  are due to The Omega Institute. They come from the trureturing repository, pull request #14609,
  "Refute finite-Fock beam-splitter extremality with a positive-parameter family". It was merged on
  9 October 2026 and preregistered in issue #14447. Its Lean file was not used here.
  * According to the pull request's provenance section, the candidate family and the witness came
    from a codex-cli search agent, and the Lean proof from codex-cli agents, under a Claude Code
    orchestrator running Claude Opus 5.5. The trureturing repository collects automated
    resolutions of arXiv conjectures.
  * This package was also written by Claude agents, so it is not an independent human check of
    the claim.
* **The question, the definitions and the claims of version 2.** They come from Van Herstraeten,
  Davis, Dias, Prata, Cerf and Chabaud, "Extreme non-negative Wigner functions",
  arXiv:2512.14831v3: the question from Section 6, the definitions from Section 2 (Wigner
  function, beam splitter, beam-splitter state, extreme point) and Appendix A (the Laguerre
  formula), the Wigner positivity of beam-splitter states from the caption of Figure 3 and from
  Section 3.1, and the squeezed-vacuum remark from Section 6.
* **Separability in infinite dimension.** The closure of the separable states follows R. F. Werner
  (Phys. Rev. A 40, 4277 (1989)) and A. S. Holevo, M. E. Shirokov and R. F. Werner (Russian Math.
  Surveys 60, 359 (2005)).
* **The perturbation size.** The Lean proof uses its own `ε = a⁶/(100(1+a²)²)`. This project's AI
  statement reviewer proposed it, because the bounds of this project's original proof plan fail
  for small `a`. The pull request uses its own perturbation size, which also shrinks like `a⁶` in
  this normalization.
* **The catalogue.** The question and the claim were found in entry F17 of the Open Quantum
  Problems catalogue (openquantumproblems.com, "Open Problems in Quantum Mechanics for AI Agents";
  Jean-Philippe Bruneton and contributors).

## AI use

Brett Kuprel directed the project; he is its human author and its responsible maintainer.
Anthropic's Claude, through Claude Code (models claude-opus-5-6 and claude-opus-5-5), wrote the
following:

* the Lean statements, before the proofs;
* the proofs and the checks of the definitions;
* Challenge.lean and Solution.lean;
* this README, `lean/build.sh`, the metadata, the preflight workflow and the records in
  `output/`.

For version 1, separate Claude agents reviewed the statement before the proof and audited the
finished package at Lean 4.33.0. For version 2, Claude Code agents running claude-opus-5-5 stated
the eleven new results and proved them; a separate agent, which did not write them, reviewed the
new statements against the source paper in three rounds; and a packaging agent moved the new
statements into Defs.lean and Challenge.lean, checked that the definitions elaborate identically
in both, and updated these documents and the records. No human expert has reviewed the statements
or the proofs. [lean/formalization.yaml](lean/formalization.yaml) records the roles, the sources
and the reviews.

The proofs did not change the statement of version 1 in Defs.lean. The proof of version 1 was
written for Lean 4.33.0 and then ported to Lean 4.37.1 and the module system; the port changed no
statement and no definition, only module headers, docstrings and a few lemma names inside proofs.
Version 2 appended its definitions to Defs.lean after those of version 1, which are unchanged.

## Layout

The `lean/` directory follows the layout of the [Palomar](https://palomar-registry.org) registry:
Challenge.lean, Solution.lean, comparator.json and formalization.yaml.
[.github/workflows/palomar-preflight.yml](.github/workflows/palomar-preflight.yml) runs Palomar's
preflight on a chosen commit.

## License

[Apache License 2.0](LICENSE).
