module

public import F17.MoreTwoModeTrace

/-!
# F17, the truncated traces are bounded by the trace norm

For finite matrices, `|Tr[G X]| ≤ ‖X‖₁ = ∑ σ_i(X)` whenever `G` is a contraction
(`norm_trace_mul_le`): with an orthonormal eigenbasis `b_i` of `X† X`,
`Tr[G X] = ∑_i ⟨b_i, G X b_i⟩` and `‖X b_i‖ = σ_i(X)`. The truncated kernel `kernelMat α N` of
`U† (D(2α)(-1)^{a†a} ⊗ 1) U` is a contraction (`norm_inner_kernelMat_le`), because
`⟨u, kernelMat α N w⟩ = sesq α u w` for vectors on the levels of `photonBlock N`. Hence
`|Tr[P_N X P_N G]| ≤ ‖P_N X P_N‖₁` (`norm_truncTrace_le`).
-/

open scoped ComplexOrder
open Matrix

@[expose] public noncomputable section

namespace F17

/-- **`|Tr[G X]| ≤ ‖X‖₁` for a contraction `G`** (finite matrices). -/
theorem norm_trace_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] (X G : Matrix ι ι ℂ)
    (hG : ∀ u w : EuclideanSpace ℂ ι,
      ‖inner ℂ u (Matrix.toEuclideanLin G w)‖ ≤ ‖u‖ * ‖w‖) :
    ‖Matrix.trace (G * X)‖ ≤ matTraceNorm X := by
  set T := Matrix.toEuclideanLin X with hTdef
  set n := Fintype.card ι
  have hn : Module.finrank ℂ (EuclideanSpace ℂ ι) = n := finrank_euclideanSpace
  have hTT := T.isSymmetric_adjoint_comp_self
  set b := hTT.eigenvectorBasis hn
  have htr : Matrix.trace (G * X) =
      ∑ i, inner ℂ (b i) (Matrix.toEuclideanLin G (T (b i))) := by
    have h1 : Matrix.trace (G * X) =
        LinearMap.trace ℂ _ (Matrix.toEuclideanLin (G * X)) := by
      rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun ι ℂ).toBasis,
        Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
    rw [h1, LinearMap.trace_eq_sum_inner _ b]
    simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, hTdef]
  have hsv : ∀ i : Fin n, ‖T (b i)‖ = T.singularValues i := by
    intro i
    rw [LinearMap.singularValues_fin T hn i]
    have h2 : ‖T (b i)‖ ^ 2 = hTT.eigenvalues hn i := by
      have h4 := hTT.apply_eigenvectorBasis hn i
      rw [LinearMap.comp_apply] at h4
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← LinearMap.adjoint_inner_right, h4,
        inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one]
      simp
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  calc ‖Matrix.trace (G * X)‖
      = ‖∑ i, inner ℂ (b i) (Matrix.toEuclideanLin G (T (b i)))‖ := by rw [htr]
    _ ≤ ∑ i, ‖inner ℂ (b i) (Matrix.toEuclideanLin G (T (b i)))‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖T (b i)‖ := Finset.sum_le_sum fun i _ =>
        (hG _ _).trans_eq (by rw [b.norm_eq_one, one_mul])
    _ = ∑ i : Fin n, T.singularValues i := Finset.sum_congr rfl fun i _ => hsv i
    _ = matTraceNorm X := by
        rw [matTraceNorm, Finsupp.sum_of_support_subset _ (s := Finset.range n) ?_ _
          (fun _ _ => rfl), Fin.sum_univ_eq_sum_range (fun i => T.singularValues i)]
        intro i hi
        by_contra h
        rw [Finset.mem_range, not_lt] at h
        exact (Finsupp.mem_support_iff.1 hi) (T.singularValues_of_finrank_le (hn ▸ h))

/-! ### The truncated kernel is a contraction -/

section Kernel

variable {N : ℕ}

/-- A vector on the levels of `photonBlock N`, extended by zero to a two-mode vector. -/
def extTM (u : EuclideanSpace ℂ (photonBlock N)) : Ell2TM :=
  ⟨fun q => if h : q ∈ photonBlock N then u ⟨q, h⟩ else 0,
    memℓp_TM (summable_of_ne_finset_zero (s := photonBlock N) fun q hq => by
      rw [dite_eq_right hq, norm_zero, zero_pow two_ne_zero])⟩

lemma extTM_coe (u : EuclideanSpace ℂ (photonBlock N)) (p : photonBlock N) :
    extTM u p = u p := dite_eq_left p.2

lemma extTM_out (u : EuclideanSpace ℂ (photonBlock N)) (q : ℕ × ℕ) (hq : q ∉ photonBlock N) :
    extTM u q = 0 := dite_eq_right hq

lemma norm_extTM (u : EuclideanSpace ℂ (photonBlock N)) : ‖extTM u‖ = ‖u‖ := by
  have h1 : HasSum (fun q => ‖extTM u q‖ ^ 2) (∑ q ∈ photonBlock N, ‖extTM u q‖ ^ 2) :=
    hasSum_sum_of_ne_finset_zero fun q hq => by
      rw [extTM_out u q hq, norm_zero, zero_pow two_ne_zero]
  have h2 := (hasSum_norm_sq_TM (extTM u)).unique h1
  rw [← Finset.sum_coe_sort] at h2
  simp only [extTM_coe] at h2
  rw [← EuclideanSpace.norm_sq_eq] at h2
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- `⟨u, kernelMat α N w⟩ = sesq α (extTM u) (extTM w)`. -/
lemma inner_kernelMat (α : ℂ) (u w : EuclideanSpace ℂ (photonBlock N)) :
    inner ℂ u (toEuclideanLin (kernelMat α N) w) = sesq α (extTM u) (extTM w) := by
  rw [sesq_eq_kernel α (extTM_out u) (extTM_out w), EuclideanSpace.inner_eq_star_dotProduct,
    ← Finset.sum_coe_sort (photonBlock N)]
  simp only [toLpLin_apply, WithLp.ofLp_toLp, dotProduct, mulVec, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [← Finset.sum_coe_sort (photonBlock N)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [extTM_coe, extTM_coe]
  simp only [kernelMat]
  ring

/-- **The truncated kernel is a contraction.** -/
lemma norm_inner_kernelMat_le (α : ℂ) (u w : EuclideanSpace ℂ (photonBlock N)) :
    ‖inner ℂ u (toEuclideanLin (kernelMat α N) w)‖ ≤ ‖u‖ * ‖w‖ := by
  rw [inner_kernelMat, ← norm_extTM u, ← norm_extTM w]
  exact norm_sesq_le α _ _

end Kernel

/-- **`|Tr[P_N X P_N G]| ≤ ‖P_N X P_N‖₁`.** -/
theorem norm_truncTrace_le (α : ℂ) (X : ℕ × ℕ → ℕ × ℕ → ℂ) (N : ℕ) :
    ‖truncTrace α X N‖ ≤ matTraceNorm (truncTwoMode X N) :=
  norm_trace_mul_le _ _ (norm_inner_kernelMat_le α)

end F17
