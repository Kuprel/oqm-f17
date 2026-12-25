module

public import F17.MoreTraceNorm

/-!
# F17, beam-splitter states of inputs in the closure of the separable states

For two-mode states `R`, `R'`,
`|W_{Tr₂[U R U†]}(α) - W_{Tr₂[U R' U†]}(α)| ≤ (2/π) ‖R - R'‖₁` (`norm_wigner_sub_le`): the
truncated traces `Tr[P_N (R - R') P_N G]` are bounded by `‖P_N (R - R') P_N‖₁ ≤ ‖R - R'‖₁`
(`norm_truncTrace_le`) and tend to `(π/2) (W_R(α) - W_{R'}(α))` (`tendsto_truncTrace_wigner`).
Approximating `R` in trace norm by separable states, which have Wigner-positive outputs
(`separableBeamSplitterStatesWignerPositive`), gives
`separableClosureBeamSplitterStatesWignerPositive`.
-/

open scoped ComplexOrder

@[expose] public noncomputable section

namespace F17

lemma truncTrace_sub (α : ℂ) (R R' : ℕ × ℕ → ℕ × ℕ → ℂ) (N : ℕ) :
    truncTrace α (fun p p' => R p p' - R' p p') N = truncTrace α R N - truncTrace α R' N := by
  have h : truncTwoMode (fun p p' => R p p' - R' p p') N =
      truncTwoMode R N - truncTwoMode R' N := rfl
  rw [truncTrace, truncTrace, truncTrace, h, Matrix.mul_sub, Matrix.trace_sub]

lemma matTraceNorm_le_of_lt {X : ℕ × ℕ → ℕ × ℕ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (h : twoModeTraceNorm X < ENNReal.ofReal ε) (N : ℕ) : matTraceNorm (truncTwoMode X N) < ε :=
  (ENNReal.ofReal_lt_ofReal_iff hε).1
    (lt_of_le_of_lt (le_iSup (fun N => ENNReal.ofReal (matTraceNorm (truncTwoMode X N))) N) h)

/-- **The Wigner function of the output is Lipschitz in the trace norm of the input**:
if `‖R - R'‖₁ < ε` then `|W_{Tr₂[U R U†]}(α) - W_{Tr₂[U R' U†]}(α)| ≤ (2/π) ε`. -/
theorem norm_wigner_sub_le (α : ℂ) {R R' : ℕ × ℕ → ℕ × ℕ → ℂ} (hR : IsTwoModeState R)
    (hR' : IsTwoModeState R') {ε : ℝ} (hε : 0 < ε)
    (h : twoModeTraceNorm (fun p p' => R p p' - R' p p') < ENNReal.ofReal ε) :
    ‖wigner (bsOutput R) α - wigner (bsOutput R') α‖ ≤ 2 / Real.pi * ε := by
  have ht := ((tendsto_truncTrace_wigner α hR).sub (tendsto_truncTrace_wigner α hR')).norm
  refine le_of_tendsto' ht fun N => ?_
  rw [← mul_sub, ← truncTrace_sub, norm_mul]
  have hpi : ‖(2 / Real.pi : ℂ)‖ = 2 / Real.pi := by
    rw [show (2 / Real.pi : ℂ) = ((2 / Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_two Real.pi_pos.le)]
  rw [hpi]
  exact mul_le_mul_of_nonneg_left
    ((norm_truncTrace_le α _ N).trans (matTraceNorm_le_of_lt hε h N).le)
    (div_nonneg zero_le_two Real.pi_pos.le)

lemma matTraceNorm_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matTraceNorm (0 : Matrix ι ι ℂ) = 0 := by
  rw [matTraceNorm, map_zero, LinearMap.singularValues_zero, Finsupp.sum_zero_index]

/-- Every separable state lies in the trace-norm closure of the separable states. -/
lemma IsSeparable.isSeparableClosure {R : ℕ × ℕ → ℕ × ℕ → ℂ} (hRs : IsSeparable R) :
    IsSeparableClosure R := by
  refine ⟨hRs.isTwoModeState, fun ε hε => ⟨R, hRs, ?_⟩⟩
  have h0 : ∀ N, truncTwoMode (fun p p' => R p p' - R p p') N = 0 := fun N =>
    Matrix.ext fun p p' => sub_self _
  simp only [twoModeTraceNorm, h0, matTraceNorm_zero, ENNReal.ofReal_zero, iSup_const]
  exact ENNReal.ofReal_pos.2 hε

/-- **Beam-splitter states of inputs in the trace-norm closure of the separable states are
Wigner-positive.** -/
theorem separableClosureBeamSplitterStatesWignerPositive :
    SeparableClosureBeamSplitterStatesWignerPositive := by
  refine ⟨fun R hRs => hRs.isSeparableClosure, fun R ⟨hR, happ⟩ => ?_⟩
  obtain ⟨V, hw, hRV⟩ := hR.exists_vectors
  refine ⟨(bsOutput_twoMode V hw hRV).1, fun α => ?_⟩
  choose R' hR's hR'n using fun k : ℕ => happ (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hb : ∀ k, ‖wigner (bsOutput (R' k)) α - wigner (bsOutput R) α‖ ≤
      2 / Real.pi * (1 / ((k : ℝ) + 1)) := fun k => by
    rw [norm_sub_rev]
    exact norm_wigner_sub_le α hR (hR's k).isTwoModeState Nat.one_div_pos_of_nat (hR'n k)
  have hlim : Filter.Tendsto (fun k => wigner (bsOutput (R' k)) α) Filter.atTop
      (nhds (wigner (bsOutput R) α)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 / Real.pi)
    rw [mul_zero] at h0
    exact squeeze_zero (fun k => norm_nonneg _) hb h0
  exact ge_of_tendsto' hlim fun k =>
    (separableBeamSplitterStatesWignerPositive.2 _ (hR's k)).2 α

end F17
