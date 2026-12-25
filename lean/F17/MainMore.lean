module

public import F17.MoreBeamSplitter
public import F17.MoreConventions
public import F17.MoreDisplacement
public import F17.MoreWigner
public import F17.MoreDensity
public import F17.MoreBSPositive
public import F17.MoreSqueezed
public import F17.MoreTrace
public import F17.MoreSeparable
public import F17.MoreClosure
public import F17.MoreTraceNormState

/-!
# OQM F17: the further results

One theorem for each statement of version 2, stated at the end of `F17/Defs.lean` (and
re-exported by `F17/DefsMore.lean`):

* `beamSplitterIsExp`: `beamSplitter` is the matrix of `exp(π/4 (a† b - a b†))`, block by block
  with Mathlib's `NormedSpace.exp`.
* `beamSplitterConventions`: the opposite sign of the beam splitter, keeping the other output mode
  and exchanging the inputs give the same state for the family `(|0⟩ ± a|2⟩)/√(1+a²)`.
* `displacementIsExp`: `displacement α` is the matrix of `exp(α a† - α* a)` on Fock states.
* `wignerIsTrace`: `wigner ρ α = (2/π) Tr[ρ D(α) (-1)^{a†a} D(α)†]` for matrices of finite
  support, and `D(α) (-1)^{a†a} D(α)† = D(2α) (-1)^{a†a}`.
* `statesAreDensityOperators`: `IsState` describes exactly the density operators on `ℓ²(ℕ)`.
* `wignerIsTraceForStates`: for every state the series of `wigner` converge, to
  `(2/π) Tr[T D(α) (-1)^{a†a} D(α)†]` in every Hilbert basis.
* `beamSplitterStatesWignerPositive`: beam-splitter states of Fock-bounded pure states are
  Wigner-positive.
* `beamSplitterStatesWignerPositiveL2`: the same for all unit vectors of `ℓ²(ℕ)`.
* `separableBeamSplitterStatesWignerPositive`: the same for `Tr₂[U ρ_sep U†]` and every finite or
  countable convex combination `ρ_sep` of product states.
* `separableClosureBeamSplitterStatesWignerPositive`: the same for every two-mode state in the
  trace-norm closure of these convex combinations (Werner's separable states).
* `squeezedVacuaNotExtreme`: for two squeezed vacua of orthogonal quadratures, which are not
  Fock-bounded, the beam-splitter state is Wigner-positive but not extreme.
-/

@[expose] public noncomputable section

namespace F17.MainMore

/-- **The beam splitter is `exp(π/4 (a† b - a b†))`.** -/
theorem beamSplitterIsExp : BeamSplitterIsExp := _root_.F17.beamSplitterIsExp

/-- **The other beam-splitter conventions give the same state for the family.** -/
theorem beamSplitterConventions : BeamSplitterConventions := _root_.F17.beamSplitterConventions

/-- **The displacement operator is `exp(α a† - α* a)`.** -/
theorem displacementIsExp : DisplacementIsExp := _root_.F17.displacementIsExp

/-- **The Wigner function is `(2/π) Tr[ρ Π(α)]`.** -/
theorem wignerIsTrace : WignerIsTrace := _root_.F17.wignerIsTrace

/-- **States are density operators.** -/
theorem statesAreDensityOperators : StatesAreDensityOperators :=
  _root_.F17.statesAreDensityOperators

/-- **The Wigner function of every state is `(2/π) Tr[ρ Π(α)]`.** -/
theorem wignerIsTraceForStates : WignerIsTraceForStates := _root_.F17.wignerIsTraceForStates

/-- **Beam-splitter states of Fock-bounded pure states are Wigner-positive.** -/
theorem beamSplitterStatesWignerPositive : BeamSplitterStatesWignerPositive :=
  _root_.F17.beamSplitterStatesWignerPositive

/-- **Beam-splitter states of square-summable inputs are Wigner-positive.** -/
theorem beamSplitterStatesWignerPositiveL2 : BeamSplitterStatesWignerPositiveL2 :=
  _root_.F17.beamSplitterStatesWignerPositiveL2

/-- **Beam-splitter states of separable inputs are Wigner-positive.** -/
theorem separableBeamSplitterStatesWignerPositive : SeparableBeamSplitterStatesWignerPositive :=
  _root_.F17.separableBeamSplitterStatesWignerPositive

/-- **Beam-splitter states of inputs in the trace-norm closure of the separable states are
Wigner-positive.** -/
theorem separableClosureBeamSplitterStatesWignerPositive :
    SeparableClosureBeamSplitterStatesWignerPositive :=
  _root_.F17.separableClosureBeamSplitterStatesWignerPositive

/-- **Without the Fock-bounded hypothesis the answer is negative.** -/
theorem squeezedVacuaNotExtreme : SqueezedVacuaNotExtreme := _root_.F17.squeezedVacuaNotExtreme

end F17.MainMore
