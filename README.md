# F17 · Fock-bounded beam-splitter states need not be extreme Wigner-positive states, proved in Lean

**Status: proved in Lean 4.37.1 with Mathlib v4.37.1, with Lean's module system.** The package has
13 Lean files (11 modules in `lean/F17/`, plus [Challenge.lean](lean/Challenge.lean) and
[Solution.lean](lean/Solution.lean)) and 2,026 lines. It adds no axiom, and it has no
`native_decide` and no `sorry` outside the statement file Challenge.lean. `#print axioms` gives
only `propext`, `Classical.choice` and `Quot.sound` for the two compared theorems and for fourteen
others ([output/audit.txt](output/audit.txt)).

Two checks have not yet been run at Lean 4.37.1: the kernel replay with `leanchecker`
([lean/build.sh](lean/build.sh) runs it) and `lake comparator` (the Palomar preflight runs it).
Before the port, at Lean 4.33.0, a separate AI audit agent replayed all 11 modules with
`leanchecker`, and they passed.

The answer is not new. The counterexample and the idea of the proof are due to The Omega Institute
(2026). Their pull request also reports a Lean proof, which leaves two reading steps unformalized.
This package proves the claim from the definitions of the source paper, and with those definitions
the two steps do not arise. No human expert has reviewed the statement or the proof.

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

The paper finds that `σ(m, n)` is extreme when both inputs are Fock states. It also notes that
without the Fock-bounded hypothesis the answer is negative (two squeezed vacua of orthogonal
quadratures). The question is entry F17 of the
[Open Quantum Problems](https://openquantumproblems.com/p/F17) catalogue, which lists the claim of
The Omega Institute as a claimed solution.

## The result

The statements are in [lean/F17/Defs.lean](lean/F17/Defs.lean); Challenge.lean is a copy:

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

Outside the comparison, [lean/F17/Main.lean](lean/F17/Main.lean) also proves two variants:

* **`familyMidpoint`.** `σ = (ρ₁ + ρ₂)/2` for two distinct `ρ₁, ρ₂ ∈ D₊`, both supported on the
  Fock levels 0 to 4.
* **`beamSplitterExtremality_false_midpoints`.** The negative answer with the paper's own
  definition of extreme points, by midpoints, without using convexity.

## The definitions, compared with the catalogue entry

Operators on the Fock space `ℓ²(ℕ)` are given by their matrix elements `ρ m n = ⟨m|ρ|n⟩`. On `ℂ`,
`0 ≤ z` means that `z` is real and nonnegative.

* **States.** `IsState ρ`: `ρ` is positive semidefinite on finitely supported vectors, and its
  diagonal sums to 1 (`HasSum`). These are the matrices of the density operators on `ℓ²(ℕ)`, a
  standard fact that is stated in the docstring but not formalized.
* **Displacement operator `D(α) = exp(α a† - α* a)`.**
  * `displacement α m n` is the closed formula
    `e^{-|α|²/2} Σ_{k ≤ min(m,n)} √(m! n!)/(k! (m-k)! (n-k)!) α^{m-k} (-α*)^{n-k}`.
  * `eq_displacement_iff` proves that it is the only matrix with `⟨0|D|0⟩ = e^{-|α|²/2}`,
    `a D = D (a + α)` and `D a† = (a† - α*) D`.
  * `displacement_orthonormal` proves that its columns are orthonormal.
* **Wigner function.**
  * `wigner ρ α = 2 / π * ∑' m, ∑' n, ρ m n * (displacement (2 * α) n m * (-1) ^ m)` is the
    Fock series of `(2/π) Tr[ρ Π(α)]`, using `Π(α) = D(2α) (-1)^{a†a}`.
  * `IsState.hasSum_wigner` proves that the series converges absolutely for every state, so no
    default value of `tsum` enters.
  * `wigner_ketBra_eq_source` proves that on `|m⟩⟨n|` it is the paper's Laguerre formula
    (Appendix A).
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
  * Spot checks: `⟨1,1|U|0,2⟩ = 1/√2`, and `⟨1,1|U|1,1⟩ = 0` (Hong–Ou–Mandel).
* **Beam-splitter state.**
  * `outputAmplitude ψ χ m n = ⟨m, n|U (ψ ⊗ χ)⟩`.
  * `beamSplitterState ψ χ m m' = ∑' n, outputAmplitude ψ χ m n * star (outputAmplitude ψ χ m' n)`.
  * It keeps the first output mode and traces out the second, as in the paper.
* **Extreme point.**
  * `Set.extremePoints ℝ WignerPositive` is Mathlib's notion, defined by open segments.
  * `mem_extremePoints_iff_midpoint` proves that on `D₊` it agrees with the paper's definition: if
    `σ = (ρ₁ + ρ₂)/2` with `ρ₁, ρ₂ ∈ D₊`, then `ρ₁ = ρ₂ = σ`.
* **The question and the claim.**
  * `BeamSplitterExtremality` is the question.
  * `evenState a = (|0⟩ + a|2⟩)/√(1+a²)`.
  * `FamilyNotExtreme` is the claim of The Omega Institute.

## Modelling choices and caveats

These points come from the statement review and from the audit:

1. **States.** States are infinite matrices in the Fock basis. That they are exactly the density
   operators is standard but not formalized.
2. **Displacement operator and beam splitter.** Both are closed formulas, characterized by their
   vacuum elements and ladder relations, which are proved.
   * That the operator exponentials satisfy these relations is textbook material and is not
     formalized.
   * The audit checked the closed formulas numerically against truncated matrix exponentials,
     to about 1e-15.
3. **Wigner function.** The Wigner function is the Fock-basis series of
   `(2/π) Tr[ρ D(α) (-1)^{a†a} D(α)†]`.
   * Its convergence and the agreement with the paper's formula on `|m⟩⟨n|` are proved.
   * Reading the series as the trace uses the usual formula for a trace.
4. **Extreme points.** The Mathlib definition and the paper's agree on `D₊`, and this is proved.
5. **Beam-splitter convention.** The convention is the paper's.
   * For this family the opposite sign, keeping the other output mode, or exchanging the inputs
     gives the same state. This was checked numerically at three values of `a`; it is not
     formalized.
   * The pull request instead uses its repository's beam splitter, which differs by a parity on
     the second mode, and leaves the correspondence unformalized. Here no correspondence is
     needed.
6. **Membership in `D₊`.** It is proved for the family only. The general fact that every
   beam-splitter state of pure inputs is Wigner-positive is not formalized; this is why
   `familyNotExtreme` is the headline theorem.
7. **Full `D₊`.** `D₊` is the set of all Wigner-positive states, of any Fock support. The pull
   request works with matrices cut off at a Fock level and leaves the passage to the full set
   unformalized. Here no such step is needed.
8. **The perturbation size.** The proof uses `ε = a⁶/(100(1+a²)²)`, which the statement reviewer
   proposed. This affects only the proof, not the statement.
   * The original plan had the bounds `ε ≤ T²/16` and `2ε ≤ a²/4`, with `T = 1 + a²`.
   * These bounds keep the Wigner functions nonnegative, but not the positivity of the `{0, 4}`
     block of the states when `a` is small: `ε` has to shrink like `a⁶`. For example,
     `ε = a⁴/1000` fails at `a = 1/20`.
9. **Scope.** The result settles the yes/no question. It does not say which Fock-bounded pairs give
   extreme states, which remains open. The paper's remark on squeezed vacua is not formalized.

## How the proof goes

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

The other modules check the definitions. The proof of the two theorems does not use them.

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

## Files

| File | Lines | Content |
|---|---|---|
| [F17/Defs.lean](lean/F17/Defs.lean) | 86 | the definitions and the two statements |
| [F17/Output.lean](lean/F17/Output.lean) | 230 | the beam-splitter state of the family |
| [F17/Wigner.lean](lean/F17/Wigner.lean) | 172 | Wigner functions and states on the levels 0, 1, 2, 4 |
| [F17/Perturbation.lean](lean/F17/Perturbation.lean) | 163 | the two Wigner-positive states around `σ` |
| [F17/Main.lean](lean/F17/Main.lean) | 102 | `familyMidpoint`, `familyNotExtreme`, `beamSplitterExtremality_false` |
| [F17/CheckDisplacement.lean](lean/F17/CheckDisplacement.lean) | 198 | ladder relations of the displacement operator |
| [F17/CheckBeamSplitter.lean](lean/F17/CheckBeamSplitter.lean) | 225 | relations of the beam splitter |
| [F17/CheckColumns.lean](lean/F17/CheckColumns.lean) | 227 | orthonormal columns, Bessel's inequality |
| [F17/CheckConvex.lean](lean/F17/CheckConvex.lean) | 262 | convergence of the Wigner series, convexity of `D₊` |
| [F17/CheckWigner.lean](lean/F17/CheckWigner.lean) | 170 | the paper's Laguerre formula; the vacuum and the one-photon state |
| [F17/Checks.lean](lean/F17/Checks.lean) | 76 | summary of the checks |
| [Challenge.lean](lean/Challenge.lean) | 102 | the definitions of Defs and the two theorems, with `sorry` |
| [Solution.lean](lean/Solution.lean) | 13 | imports Main, which proves the two theorems |

## How to check

Start by reading [lean/Challenge.lean](lean/Challenge.lean). Its 102 lines import only Mathlib and
contain the definitions and the two statements, with `sorry`.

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
  two theorems of Challenge.lean are proved in Solution.lean, with the same statements and the
  same definitions, using only `propext`, `Classical.choice` and `Quot.sound`.
* Palomar runs the same check, adding the independent kernels bundled with the toolchain.

The authors have not run these three commands at Lean 4.37.1.

Without Lake, [lean/build.sh](lean/build.sh) uses plain `lean` against a prebuilt Mathlib v4.37.1:

* It compiles every module with warnings as errors. Challenge.lean is compiled without that flag,
  and the script fails on any message there other than its two "declaration uses `sorry`"
  warnings.
* It prints the axioms of the two theorems and of fourteen others, and fails on any axiom other
  than the three standard ones.
* It replays every module in the kernel with `leanchecker`.

Set `LEAN` to a Lean 4.37.1 binary and `PKG` to a directory of lake packages built at the
manifest's revisions. The default paths are those of the author's machine.

[output/audit.txt](output/audit.txt) records the checks run so far at Lean 4.37.1:

* the compilation of every module with warnings as errors;
* the axiom report.

Wrapper scripts produced it, calling the same Lean binary with the same flags as build.sh; it is
not the output of build.sh. It contains no `leanchecker` replay and no Comparator run.

## Credits

* **The counterexample.** The family `(|0⟩ ± a|2⟩)/√(1+a²)`, `a > 0`, and the idea of the proof
  are due to The Omega Institute. They come from the trureturing repository, pull request #14609,
  "Refute finite-Fock beam-splitter extremality with a positive-parameter family". It was merged on
  9 October 2026 and preregistered in issue #14447. Its Lean file was not used here.
* **The question and the definitions.** They come from Van Herstraeten, Davis, Dias, Prata, Cerf
  and Chabaud, "Extreme non-negative Wigner functions", arXiv:2512.14831v3, Section 6.
* **The perturbation size.** The Lean proof uses its own `ε = a⁶/(100(1+a²)²)`. This project's AI
  statement reviewer proposed it, because the bounds of the original plan fail for small `a`.
* **The catalogue.** The question and the claim were found in entry F17 of Open Problems in
  Quantum Mechanics for AI Agents (Jean-Philippe Bruneton and contributors).

## AI use

Brett Kuprel directed the project. Anthropic's Claude, through Claude Code (models
claude-opus-5-6 and claude-opus-5-5), wrote the following:

* the Lean statement, before the proof;
* the proof and the checks of the definitions;
* this README, `lean/build.sh` and the metadata.

Separate Claude agents reviewed the statement before the proof and audited the finished package at
Lean 4.33.0. No human expert has reviewed the statement or the proof.
[lean/formalization.yaml](lean/formalization.yaml) records the roles, the sources and the reviews.

The proof did not change the statement in `Defs.lean`. The proof was written for Lean 4.33.0 and
then ported to Lean 4.37.1 and the module system. The port changed no statement and no
definition, only module headers, docstrings and a few lemma names inside proofs.

## Layout

The `lean/` directory follows the layout of the [Palomar](https://palomar-registry.org) registry:
Challenge.lean, Solution.lean, comparator.json and formalization.yaml.
[.github/workflows/palomar-preflight.yml](.github/workflows/palomar-preflight.yml) runs Palomar's
preflight on a chosen commit.

## License

[Apache License 2.0](LICENSE).
