module

public import F17.MoreTraceNorm

/-!
# F17, the trace norm of a two-mode state is one

A check of the definition `twoModeTraceNorm`: for a positive semidefinite matrix the sum of the
singular values is the trace (`matTraceNorm_eq_trace`; with an eigenbasis `b_i` of `A† A = A²`,
`A b_i = σ_i b_i`), so for a two-mode state `R` the truncations have trace norm
`∑_{j + k ≤ N} ⟨j, k| R |j, k⟩`, and `twoModeTraceNorm R = 1 = Tr R`
(`twoModeTraceNorm_of_isTwoModeState`), as for the usual trace norm `Tr √(R† R) = Tr R`.
-/

open scoped ComplexOrder
open Matrix

@[expose] public noncomputable section

namespace F17

/-- **The trace norm of a positive semidefinite matrix is its trace.** -/
theorem matTraceNorm_eq_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : ∀ x : EuclideanSpace ℂ ι, 0 ≤ inner ℂ x (toEuclideanLin A x)) :
    (matTraceNorm A : ℂ) = A.trace := by
  set T := toEuclideanLin A with hTdef
  set n := Fintype.card ι
  have hn : Module.finrank ℂ (EuclideanSpace ℂ ι) = n := finrank_euclideanSpace
  have hsym : T.IsSymmetric := (LinearMap.isSymmetric_iff_inner_map_self_real T).2 fun v => by
    have him : (inner ℂ v (T v)).im = 0 := (Complex.nonneg_iff.1 (hA v)).2.symm
    rw [inner_conj_symm, ← inner_conj_symm (T v) v]
    exact (Complex.conj_eq_iff_im.2 him).symm
  have hTT := T.isSymmetric_adjoint_comp_self
  set b := hTT.eigenvectorBasis hn
  have htr : A.trace = ∑ i, inner ℂ (b i) (T (b i)) := by
    rw [← LinearMap.trace_eq_sum_inner T b, LinearMap.trace_eq_matrix_trace ℂ
      (EuclideanSpace.basisFun ι ℂ).toBasis, hTdef, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  have hev : ∀ i : Fin n, T (b i) = ((T.singularValues i : ℝ) : ℂ) • b i := by
    intro i
    set lam := hTT.eigenvalues hn i
    have h4 := hTT.apply_eigenvectorBasis hn i
    rw [LinearMap.comp_apply] at h4
    have hTT' : T (T (b i)) = (lam : ℂ) • b i := by
      refine ext_inner_left ℂ fun y => ?_
      rw [← hsym, ← LinearMap.adjoint_inner_right, h4]
      rfl
    have hl : ‖T (b i)‖ ^ 2 = lam := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← LinearMap.adjoint_inner_right, h4,
        inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one]
      simp
      rfl
    set c := T.singularValues i
    have hc : c = √lam := LinearMap.singularValues_fin T hn i
    have hc0 : 0 ≤ c := T.singularValues_nonneg i
    have hcl : c ^ 2 = lam := by rw [hc, Real.sq_sqrt (hl ▸ by positivity)]
    set z := T (b i) - (c : ℂ) • b i
    have hz : T z + (c : ℂ) • z = 0 := by
      simp only [z, map_sub, map_smul, hTT', smul_sub, smul_smul]
      rw [← Complex.ofReal_mul, ← sq, hcl]
      abel
    have hzz : inner ℂ z (T z) + (c : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) = 0 := by
      have h := congrArg (inner ℂ z) hz
      rw [inner_add_right, inner_smul_right, inner_zero_right, inner_self_eq_norm_sq_to_K] at h
      push_cast
      exact h
    have hre := congrArg Complex.re hzz
    simp only [Complex.add_re, Complex.zero_re, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    have h1 := (Complex.nonneg_iff.1 (hA z)).1
    have h2 : c * ‖z‖ ^ 2 = 0 := by
      have : 0 ≤ c * ‖z‖ ^ 2 := by positivity
      linarith
    rcases mul_eq_zero.1 h2 with h | h
    · have hT0 : T (b i) = 0 := by
        rw [← norm_eq_zero, ← sq_eq_zero_iff, hl, ← hcl, h]
        norm_num
      rw [hT0, h, Complex.ofReal_zero, zero_smul]
    · rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h
      exact h
  rw [htr]
  calc (matTraceNorm A : ℂ) = ∑ i : Fin n, ((T.singularValues i : ℝ) : ℂ) := by
        rw [matTraceNorm, Finsupp.sum_of_support_subset _ (s := Finset.range n) ?_ _
          (fun _ _ => rfl), Complex.ofReal_sum,
          Fin.sum_univ_eq_sum_range (fun i => ((T.singularValues i : ℝ) : ℂ))]
        intro i hi
        by_contra h
        rw [Finset.mem_range, not_lt] at h
        exact (Finsupp.mem_support_iff.1 hi) (T.singularValues_of_finrank_le (hn ▸ h))
    _ = ∑ i, inner ℂ (b i) (T (b i)) := Finset.sum_congr rfl fun i _ => by
        rw [hev, inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one]
        simp

lemma IsTwoModeState.diag_nonneg {R : ℕ × ℕ → ℕ × ℕ → ℂ} (hR : IsTwoModeState R)
    (p : ℕ × ℕ) : 0 ≤ R p p := by
  have h := hR.1 (Finsupp.single p 1)
  rwa [Finsupp.support_single p one_ne_zero, Finset.sum_singleton,
    Finset.sum_singleton, Finsupp.single_eq_same, star_one, one_mul, mul_one] at h

/-- The truncations of a two-mode state are positive semidefinite. -/
lemma IsTwoModeState.inner_trunc_nonneg {R : ℕ × ℕ → ℕ × ℕ → ℂ} (hR : IsTwoModeState R) (N : ℕ)
    (x : EuclideanSpace ℂ (photonBlock N)) :
    0 ≤ inner ℂ x (toEuclideanLin (truncTwoMode R N) x) := by
  set v : ℕ × ℕ →₀ ℂ := Finsupp.onFinset (photonBlock N) (fun q => extTM x q)
    (fun q hq => by_contra fun h => hq (extTM_out x q h)) with hv
  have hsub : v.support ⊆ photonBlock N := Finsupp.support_onFinset_subset
  have hvc : ∀ p : photonBlock N, v p = x p := fun p => by
    rw [hv, Finsupp.onFinset_apply, extTM_coe]
  have e : ∑ p ∈ v.support, ∑ p' ∈ v.support, star (v p) * R p p' * v p' =
      ∑ p ∈ photonBlock N, ∑ p' ∈ photonBlock N, star (v p) * R p p' * v p' := by
    rw [Finset.sum_subset hsub ?_]
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_subset hsub fun p' _ hp' => ?_
      rw [Finsupp.notMem_support_iff.1 hp', mul_zero]
    · intro p _ hp
      refine Finset.sum_eq_zero fun p' _ => ?_
      rw [Finsupp.notMem_support_iff.1 hp, star_zero, zero_mul, zero_mul]
  have h := hR.1 v
  rw [e, ← Finset.sum_coe_sort (photonBlock N)] at h
  convert h using 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [toLpLin_apply, WithLp.ofLp_toLp, dotProduct, mulVec, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_coe_sort (photonBlock N)]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [hvc, hvc]
  simp only [truncTwoMode]
  ring

/-- The truncations of a two-mode state have trace norm `∑_{j + k ≤ N} ⟨j, k| R |j, k⟩`. -/
lemma IsTwoModeState.matTraceNorm_trunc {R : ℕ × ℕ → ℕ × ℕ → ℂ} (hR : IsTwoModeState R)
    (N : ℕ) : matTraceNorm (truncTwoMode R N) = ∑ p ∈ photonBlock N, (R p p).re := by
  have h := matTraceNorm_eq_trace _ (hR.inner_trunc_nonneg N)
  have h2 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h2
  rw [h2, Matrix.trace, Complex.re_sum, ← Finset.sum_coe_sort (photonBlock N)]
  rfl

/-- **The trace norm of a two-mode state is one**, as `Tr √(R† R) = Tr R = 1`. -/
theorem twoModeTraceNorm_of_isTwoModeState {R : ℕ × ℕ → ℕ × ℕ → ℂ} (hR : IsTwoModeState R) :
    twoModeTraceNorm R = 1 := by
  have hre : HasSum (fun p => (R p p).re) 1 := by
    simpa using hR.2.mapL Complex.reCLM
  have h0 : ∀ p, 0 ≤ (R p p).re := fun p => (Complex.nonneg_iff.1 (hR.diag_nonneg p)).1
  have hmono : Monotone fun N => ∑ p ∈ photonBlock N, (R p p).re := fun N N' hN =>
    Finset.sum_le_sum_of_subset_of_nonneg (photonBlock_mono hN) fun p _ _ => h0 p
  have hlim : Filter.Tendsto (fun N => ∑ p ∈ photonBlock N, (R p p).re) Filter.atTop (nhds 1) :=
    hre.comp (Filter.tendsto_atTop_finset_of_monotone photonBlock_mono fun p =>
      ⟨p.1 + p.2, mem_photonBlock.2 le_rfl⟩)
  rw [twoModeTraceNorm]
  simp only [hR.matTraceNorm_trunc]
  rw [iSup_eq_of_tendsto (fun N N' hN => ENNReal.ofReal_le_ofReal (hmono hN))
    (ENNReal.tendsto_ofReal hlim), ENNReal.ofReal_one]

end F17
