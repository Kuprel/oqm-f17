module

public import F17.DefsMore
public import F17.CheckConvex

/-!
# F17, the states of `Defs.lean` are the density operators on `ℓ²(ℕ)`

`IsState ρ` says that the matrix `ρ` is positive semidefinite on finitely supported vectors and
that its diagonal sums to one. Such a matrix is Hilbert–Schmidt, `|ρ m n|² ≤ ρ m m ρ n n`
(`IsState.norm_sq_le`), so `(ρ x)_m = ∑ₙ ρ m n xₙ` is a bounded operator `stateOp` on `ℓ²(ℕ)` of
norm at most one, with matrix elements `ρ m n` (`inner_stateOp`). It is self-adjoint and positive,
by density of the finitely supported vectors (`stateOp_isPositive`). For a positive operator `T`
the sum `∑ₙ ⟨bₙ, T bₙ⟩` does not depend on the Hilbert basis `b`: with `S = √T` (the continuous
functional calculus of Mathlib) both sums are the double sum `∑ₙ ∑ₖ |⟨bₙ, S eₖ⟩|²`, by Parseval's
identity (`hasSum_basis_of_isPositive`). A bounded operator is determined by its matrix elements
(`op_ext`). Conversely the matrix of a density operator satisfies `IsState`.
-/

open scoped ComplexOrder

@[expose] public noncomputable section

namespace F17

/-- The Hilbert space `ℓ²(ℕ)`. -/
abbrev Ell2 : Type := lp (fun _ : ℕ => ℂ) 2

/-! ### `ℓ²(ℕ)` -/

lemma inner_fockVector_left (n : ℕ) (x : Ell2) : inner ℂ (fockVector n) x = x n := by
  rw [fockVector, lp.inner_single_left, RCLike.inner_apply', map_one, one_mul]

lemma inner_fockVector_right (n : ℕ) (x : Ell2) : inner ℂ x (fockVector n) = star (x n) := by
  rw [fockVector, lp.inner_single_right, RCLike.inner_apply', mul_one]
  rfl

lemma hasSum_norm_sq (x : Ell2) : HasSum (fun n => ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) x

lemma memℓp_two {f : ℕ → ℂ} (hf : Summable fun n => ‖f n‖ ^ 2) : Memℓp f 2 :=
  memℓp_gen (by simpa using hf)

/-- The standard Hilbert basis of `ℓ²(ℕ)` is the basis of Fock states. -/
lemma default_apply (n : ℕ) : (default : HilbertBasis ℕ ℂ Ell2) n = fockVector n :=
  HilbertBasis.repr_self default n

/-- A bounded operator on `ℓ²(ℕ)` is determined by its matrix elements. -/
lemma op_ext {S S' : Ell2 →L[ℂ] Ell2}
    (h : ∀ m n, inner ℂ (fockVector m) (S (fockVector n)) =
      inner ℂ (fockVector m) (S' (fockVector n))) : S = S' := by
  refine lp.ext_continuousLinearMap (p := 2) (by norm_num) fun i => ?_
  refine ContinuousLinearMap.ext_ring ?_
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
  ext m
  have hm := h m i
  rw [inner_fockVector_left, inner_fockVector_left] at hm
  exact hm

/-- The quadratic form of an operator on a finitely supported vector. -/
lemma inner_sum_smul (T : Ell2 →L[ℂ] Ell2) (s : Finset ℕ) (a : ℕ → ℂ) :
    inner ℂ (∑ m ∈ s, a m • fockVector m) (T (∑ n ∈ s, a n • fockVector n)) =
      ∑ m ∈ s, ∑ n ∈ s, star (a m) * inner ℂ (fockVector m) (T (fockVector n)) * a n := by
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.star_def]
  ring

/-! ### The operator of a state -/

variable {ρ : ℕ → ℕ → ℂ}

/-- A state is Hilbert–Schmidt: `|ρ m n|² ≤ ρ m m ρ n n`. -/
lemma IsState.norm_sq_le (h : IsState ρ) (m n : ℕ) :
    ‖ρ m n‖ ^ 2 ≤ (ρ m m).re * (ρ n n).re := by
  obtain ⟨B, hB⟩ := h.exists_factor {m, n}
  have hm : m ∈ ({m, n} : Finset ℕ) := by simp
  have hn : n ∈ ({m, n} : Finset ℕ) := by simp
  have h1 : ‖ρ m n‖ ≤ ∑ k, ‖B k m‖ * ‖B k n‖ := by
    rw [hB m hm n hn]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [norm_mul, norm_star]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖B k m‖) (fun k => ‖B k n‖)
  rw [← diag_re_eq (hB m hm m hm), ← diag_re_eq (hB n hn n hn)] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- A finite block of a state is positive semidefinite, on any finite set. -/
lemma IsState.quad_nonneg (h : IsState ρ) (s : Finset ℕ) (a : ℕ → ℂ) :
    0 ≤ ∑ m ∈ s, ∑ n ∈ s, star (a m) * ρ m n * a n := by
  classical
  let v : ℕ →₀ ℂ := Finsupp.onFinset s (fun n => if n ∈ s then a n else 0) fun n hn => by
    by_contra hns
    exact hn (ite_eq_right hns)
  have hv : ∀ n, v n = if n ∈ s then a n else 0 := fun n => rfl
  have hsub : v.support ⊆ s := Finsupp.support_onFinset_subset
  have e : ∑ m ∈ v.support, ∑ n ∈ v.support, star (v m) * ρ m n * v n =
      ∑ m ∈ s, ∑ n ∈ s, star (a m) * ρ m n * a n := by
    rw [Finset.sum_subset hsub fun m _ hm => ?_]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.sum_subset hsub fun n _ hn => ?_]
      · refine Finset.sum_congr rfl fun n hn => ?_
        simp [hv, hm, hn]
      · rw [Finsupp.notMem_support_iff.1 hn, mul_zero]
    · rw [Finsupp.notMem_support_iff.1 hm, star_zero]
      simp
  rw [← e]
  exact h.1 v

/-- The row `m` of a state, conjugated: `⟨stateRow m, x⟩ = ∑ₙ ρ m n xₙ`. -/
def stateRow (h : IsState ρ) (m : ℕ) : Ell2 :=
  ⟨fun n => star (ρ m n), memℓp_two (h.sqSum_row m).star⟩

lemma stateRow_apply (h : IsState ρ) (m n : ℕ) : stateRow h m n = star (ρ m n) := rfl

lemma norm_sq_stateRow_le (h : IsState ρ) (m : ℕ) : ‖stateRow h m‖ ^ 2 ≤ (ρ m m).re := by
  have h2 : HasSum (fun n => (ρ m m).re * (ρ n n).re) ((ρ m m).re * 1) :=
    h.hasSum_diag_re.mul_left _
  rw [mul_one] at h2
  refine hasSum_le (fun n => ?_) (hasSum_norm_sq (stateRow h m)) h2
  rw [stateRow_apply, norm_star]
  exact h.norm_sq_le m n

lemma norm_inner_stateRow_sq_le (h : IsState ρ) (m : ℕ) (x : Ell2) :
    ‖inner ℂ (stateRow h m) x‖ ^ 2 ≤ (ρ m m).re * ‖x‖ ^ 2 :=
  calc ‖inner ℂ (stateRow h m) x‖ ^ 2 ≤ (‖stateRow h m‖ * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    _ = ‖stateRow h m‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ _
    _ ≤ (ρ m m).re * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (norm_sq_stateRow_le h m) (by positivity)

lemma summable_inner_stateRow (h : IsState ρ) (x : Ell2) :
    Summable fun m => ‖inner ℂ (stateRow h m) x‖ ^ 2 :=
  Summable.of_nonneg_of_le (fun _ => by positivity) (norm_inner_stateRow_sq_le h · x)
    (h.hasSum_diag_re.summable.mul_right _)

/-- The vector `ρ x`. -/
def stateVec (h : IsState ρ) (x : Ell2) : Ell2 :=
  ⟨fun m => inner ℂ (stateRow h m) x, memℓp_two (summable_inner_stateRow h x)⟩

lemma stateVec_apply (h : IsState ρ) (x : Ell2) (m : ℕ) :
    stateVec h x m = inner ℂ (stateRow h m) x := rfl

lemma norm_stateVec_le (h : IsState ρ) (x : Ell2) : ‖stateVec h x‖ ≤ ‖x‖ := by
  have h2 : HasSum (fun m => (ρ m m).re * ‖x‖ ^ 2) (1 * ‖x‖ ^ 2) := h.hasSum_diag_re.mul_right _
  rw [one_mul] at h2
  have h3 : ‖stateVec h x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
    hasSum_le (fun m => by rw [stateVec_apply]; exact norm_inner_stateRow_sq_le h m x)
      (hasSum_norm_sq _) h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3

/-- The bounded operator with matrix `ρ`. -/
def stateOp (h : IsState ρ) : Ell2 →L[ℂ] Ell2 :=
  LinearMap.mkContinuous
    { toFun := stateVec h
      map_add' := fun x y => by
        ext m
        simp only [stateVec_apply, FunLike.coe_add, Pi.add_apply, inner_add_right]
      map_smul' := fun c x => by
        ext m
        simp only [stateVec_apply, FunLike.coe_smul, Pi.smul_apply, inner_smul_right, smul_eq_mul,
          RingHom.id_apply] }
    1 fun x => by simpa using norm_stateVec_le h x

lemma stateOp_apply (h : IsState ρ) (x : Ell2) (m : ℕ) :
    stateOp h x m = inner ℂ (stateRow h m) x := rfl

/-- The matrix elements of `stateOp h` are `ρ m n`. -/
lemma inner_stateOp (h : IsState ρ) (m n : ℕ) :
    inner ℂ (fockVector m) (stateOp h (fockVector n)) = ρ m n := by
  rw [inner_fockVector_left, stateOp_apply, inner_fockVector_right, stateRow_apply, star_star]

lemma stateOp_isSelfAdjoint (h : IsState ρ) : IsSelfAdjoint (stateOp h) := by
  change star (stateOp h) = stateOp h
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine op_ext fun m n => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_stateOp, inner_stateOp]
  exact h.star_apply m n

/-- The operator of a state is positive. -/
lemma stateOp_isPositive (h : IsState ρ) : (stateOp h).IsPositive := by
  refine ContinuousLinearMap.isPositive_def'.2 ⟨stateOp_isSelfAdjoint h, fun x => ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex]
  have hF : Continuous fun y : Ell2 => (inner ℂ (stateOp h y) y).re :=
    Complex.continuous_re.comp ((stateOp h).continuous.inner continuous_id)
  have ht := (hF.tendsto x).comp (lp.hasSum_single (p := 2) (by norm_num) x).tendsto_sum_nat
  refine ge_of_tendsto' ht fun N => ?_
  have e : ∑ n ∈ Finset.range N, lp.single 2 n (x n) =
      ∑ n ∈ Finset.range N, x n • fockVector n :=
    Finset.sum_congr rfl fun n _ => by rw [fockVector, ← lp.single_smul, smul_eq_mul, mul_one]
  simp only [Function.comp_apply, e]
  rw [← inner_conj_symm, Complex.conj_re, inner_sum_smul]
  simp only [inner_stateOp]
  exact (Complex.nonneg_iff.1 (h.quad_nonneg _ x)).1

/-! ### The trace of a positive operator does not depend on the basis -/

/-- If `T = S²` with `S` self-adjoint, and `∑ₙ ⟨eₙ, T eₙ⟩ = t` in the basis of Fock states, then
`∑ₙ ⟨bₙ, T bₙ⟩ = t` in every Hilbert basis `b`: both are `∑ₙ ∑ₖ |⟨bₙ, S eₖ⟩|²`. -/
lemma hasSum_basis_of_sq {T S : Ell2 →L[ℂ] Ell2} (hS : IsSelfAdjoint S) (hSS : S * S = T)
    {t : ℝ} (h0 : HasSum (fun n => (inner ℂ (fockVector n) (T (fockVector n))).re) t)
    (b : HilbertBasis ℕ ℂ Ell2) : HasSum (fun n => inner ℂ (b n) (T (b n))) (t : ℂ) := by
  have hsym : ∀ x y, inner ℂ (S x) y = inner ℂ x (S y) := fun x y => hS.isSymmetric x y
  have hq : ∀ v, inner ℂ v (T v) = ((‖S v‖ ^ 2 : ℝ) : ℂ) := fun v => by
    rw [← hSS, show (S * S) v = S (S v) from rfl, ← hsym, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hrow : ∀ n, HasSum (fun k => ‖inner ℂ (b n) (S (fockVector k))‖ ^ 2) (‖S (b n)‖ ^ 2) :=
    fun n => (hasSum_norm_sq (S (b n))).congr_fun fun k => by
      rw [norm_inner_symm, hsym, inner_fockVector_left]
  have hcol : ∀ k, HasSum (fun n => ‖inner ℂ (b n) (S (fockVector k))‖ ^ 2)
      (‖S (fockVector k)‖ ^ 2) := fun k => b.hasSum_norm_inner_sq _
  have hdiag : HasSum (fun k => ‖S (fockVector k)‖ ^ 2) t :=
    h0.congr_fun fun k => by rw [hq, Complex.ofReal_re]
  have hg : Summable fun p : ℕ × ℕ => ‖inner ℂ (b p.2) (S (fockVector p.1))‖ ^ 2 :=
    (summable_prod_of_nonneg fun p =>
      (by positivity : (0 : ℝ) ≤ ‖inner ℂ (b p.2) (S (fockVector p.1))‖ ^ 2)).2
      ⟨fun k => (hcol k).summable, hdiag.summable.congr fun k => ((hcol k).tsum_eq).symm⟩
  have hgt : HasSum (fun p : ℕ × ℕ => ‖inner ℂ (b p.2) (S (fockVector p.1))‖ ^ 2) t := by
    have h1 := hg.hasSum
    rwa [(h1.prod_fiberwise fun k => hcol k).unique hdiag] at h1
  have hft : HasSum (fun p : ℕ × ℕ => ‖inner ℂ (b p.1) (S (fockVector p.2))‖ ^ 2) t :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.1 hgt
  exact (Complex.hasSum_ofReal.2 (hft.prod_fiberwise hrow)).congr_fun fun n => hq (b n)

/-- For a positive operator `T`, if `∑ₙ ⟨eₙ, T eₙ⟩ = t` in the basis of Fock states, then
`∑ₙ ⟨bₙ, T bₙ⟩ = t` in every Hilbert basis `b`; take `S = √T`. -/
lemma hasSum_basis_of_isPositive {T : Ell2 →L[ℂ] Ell2} (hT : T.IsPositive) {t : ℝ}
    (h0 : HasSum (fun n => (inner ℂ (fockVector n) (T (fockVector n))).re) t)
    (b : HilbertBasis ℕ ℂ Ell2) : HasSum (fun n => inner ℂ (b n) (T (b n))) (t : ℂ) :=
  hasSum_basis_of_sq (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T))
    (CFC.sqrt_mul_sqrt_self T (ContinuousLinearMap.nonneg_iff_isPositive.2 hT)) h0 b

/-! ### States are density operators -/

/-- **Item 5.** The matrices with `IsState` are exactly the matrices of the density operators on
`ℓ²(ℕ)`, and the operator is unique. -/
theorem statesAreDensityOperators : StatesAreDensityOperators := by
  intro ρ
  constructor
  · intro h
    refine ⟨stateOp h, ⟨⟨stateOp_isPositive h, fun b => ?_⟩,
      fun m n => (inner_stateOp h m n).symm⟩,
      fun T' hT' => op_ext fun m n => by rw [← hT'.2, inner_stateOp]⟩
    have := hasSum_basis_of_isPositive (stateOp_isPositive h) (t := 1) ?_ b
    · simpa using this
    · simpa only [inner_stateOp] using h.hasSum_diag_re
  · rintro ⟨T, ⟨⟨hpos, htr⟩, hmat⟩, -⟩
    refine ⟨fun v => ?_, ?_⟩
    · have e := inner_sum_smul T v.support v
      simp only [← hmat] at e
      rw [← e]
      exact hpos.inner_nonneg_right _
    · have := htr default
      simp only [default_apply, ← hmat] at this
      exact this

end F17
