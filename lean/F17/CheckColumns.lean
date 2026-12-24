module

public import F17.CheckDisplacement

/-!
# F17, checks of the definitions: the displacement operator is an isometry

The columns `D(β)|m⟩` of the matrix `displacement β` are square-summable and orthonormal
(`displacement_orthonormal`). The proof uses only the vacuum column and the two ladder relations.
Bessel's inequality for these columns (`displacement_bessel`) is what makes the series of the Wigner
function converge for every state; see `F17/CheckConvex.lean`.
-/

open scoped ComplexOrder Nat

@[expose] public noncomputable section

namespace F17

/-! ### Square-summable sequences -/

/-- `f` is square-summable. -/
def SqSum (f : ℕ → ℂ) : Prop := Summable fun n => ‖f n‖ ^ 2

lemma SqSum.add {f g : ℕ → ℂ} (hf : SqSum f) (hg : SqSum g) : SqSum fun n => f n + g n := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((Summable.add hf hg).mul_left 2)
  have h1 := norm_add_le (f n) (g n)
  have h2 := norm_nonneg (f n + g n)
  nlinarith [sq_nonneg (‖f n‖ - ‖g n‖), norm_nonneg (f n), norm_nonneg (g n)]

lemma SqSum.const_mul {f : ℕ → ℂ} (hf : SqSum f) (c : ℂ) : SqSum fun n => c * f n := by
  have h := Summable.mul_left (‖c‖ ^ 2) hf
  simpa only [SqSum, norm_mul, mul_pow] using h

lemma SqSum.summable_mul {f g : ℕ → ℂ} (hf : SqSum f) (hg : SqSum g) :
    Summable fun n => f n * g n := by
  refine Summable.of_norm_bounded (Summable.add hf hg) fun n => ?_
  rw [norm_mul]
  nlinarith [sq_nonneg (‖f n‖ - ‖g n‖), sq_nonneg (‖f n‖), sq_nonneg (‖g n‖)]

lemma SqSum.star {f : ℕ → ℂ} (hf : SqSum f) : SqSum fun n => star (f n) := by
  simpa only [SqSum, norm_star] using hf

lemma sqSum_succ_iff {f : ℕ → ℂ} : SqSum (fun n => f (n + 1)) ↔ SqSum f :=
  summable_nat_add_iff (f := fun n => ‖f n‖ ^ 2) 1

lemma norm_sq_sqrt_mul (n : ℕ) (z : ℂ) : ‖((√(n + 1) : ℝ) : ℂ) * z‖ ^ 2 = (n + 1) * ‖z‖ ^ 2 := by
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]

/-- If `f` and `√(n+1) f(n+1)` are square-summable, then so is `√(n+1) f(n)`. -/
lemma SqSum.lift {f : ℕ → ℂ} (hf : SqSum f)
    (hg : SqSum fun n => ((√(n + 1) : ℝ) : ℂ) * f (n + 1)) :
    SqSum fun n => ((√(n + 1) : ℝ) : ℂ) * f n := by
  have h1 : Summable fun n : ℕ => (n : ℝ) * ‖f n‖ ^ 2 := by
    refine (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) * ‖f n‖ ^ 2) 1).1 ?_
    refine Summable.congr hg fun n => ?_
    rw [norm_sq_sqrt_mul]
    push_cast
    rfl
  refine Summable.congr (h1.add hf) fun n => ?_
  rw [norm_sq_sqrt_mul]
  ring

/-! ### The columns of the displacement operator -/

lemma norm_sq_displacement_zero (β : ℂ) (n : ℕ) :
    ‖displacement β n 0‖ ^ 2 = Real.exp (-‖β‖ ^ 2) * ((‖β‖ ^ 2) ^ n / n !) := by
  have h : displacement β n 0 = ((Real.exp (-‖β‖ ^ 2 / 2) * (√(n !) / n !) : ℝ) : ℂ) * β ^ n := by
    simp [displacement]
    ring
  have hn : (0 : ℝ) < n ! := by positivity
  rw [h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, div_pow,
    Real.sq_sqrt hn.le, norm_pow, ← pow_mul, ← pow_mul, mul_comm n 2, ← Real.exp_natCast_mul]
  have : ((2 : ℕ) : ℝ) * (-‖β‖ ^ 2 / 2) = -‖β‖ ^ 2 := by push_cast; ring
  rw [this]
  field_simp

/-- The vacuum column has norm one. -/
lemma hasSum_displacement_zero (β : ℂ) : HasSum (fun n => ‖displacement β n 0‖ ^ 2) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (‖β‖ ^ 2 : ℝ)).mul_left (Real.exp (-‖β‖ ^ 2))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  refine h.congr_fun fun n => ?_
  exact norm_sq_displacement_zero β n

/-- The columns, also with the weight `√(n+1)`, are square-summable. -/
lemma sqSum_displacement (β : ℂ) (m : ℕ) : SqSum (fun n => displacement β n m) ∧
    SqSum fun n => ((√(n + 1) : ℝ) : ℂ) * displacement β n m := by
  induction m with
  | zero =>
    have h0 : SqSum fun n => displacement β n 0 := (hasSum_displacement_zero β).summable
    refine ⟨h0, h0.lift ?_⟩
    have : (fun n : ℕ => ((√(n + 1) : ℝ) : ℂ) * displacement β (n + 1) 0) =
        fun n => β * displacement β n 0 := by
      funext n
      rw [displacement_annihilation]
      simp
    rw [this]
    exact h0.const_mul β
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 : SqSum fun n => ((√n : ℝ) : ℂ) * displacement β (n - 1) m := by
      refine sqSum_succ_iff.1 ?_
      simpa using h2
    have h4 : SqSum fun n => displacement β n (m + 1) := by
      have h := (h3.add (h1.const_mul (-star β))).const_mul (((√(m + 1) : ℝ) : ℂ)⁻¹)
      refine Summable.congr h fun n => ?_
      beta_reduce
      rw [neg_mul, ← sub_eq_add_neg, ← displacement_creation,
        inv_mul_cancel_left₀ (sqrt_succ_ne_zero m)]
    refine ⟨h4, h4.lift ?_⟩
    have : (fun n : ℕ => ((√(n + 1) : ℝ) : ℂ) * displacement β (n + 1) (m + 1)) =
        fun n => ((√((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * displacement β n m +
          β * displacement β n (m + 1) := by
      funext n
      rw [displacement_annihilation, Nat.add_sub_cancel]
    rw [this]
    exact (h1.const_mul _).add (h4.const_mul β)

/-- The inner product of two columns. -/
def gram (β : ℂ) (m' m : ℕ) : ℂ := ∑' n, star (displacement β n m') * displacement β n m

lemma summable_gram (β : ℂ) (m' m : ℕ) :
    Summable fun n => star (displacement β n m') * displacement β n m :=
  (sqSum_displacement β m').1.star.summable_mul (sqSum_displacement β m).1

lemma gram_star (β : ℂ) (m' m : ℕ) : star (gram β m' m) = gram β m m' := by
  unfold gram
  rw [tsum_star]
  refine tsum_congr fun n => ?_
  rw [star_mul', star_star, mul_comm]

/-- The ladder relations move a quantum from one column to the other. -/
lemma gram_succ (β : ℂ) (m' m : ℕ) :
    ((√(m + 1) : ℝ) : ℂ) * gram β m' (m + 1) = ((√m' : ℝ) : ℂ) * gram β (m' - 1) m := by
  have hs : Summable fun n =>
      star (displacement β n m') * (((√n : ℝ) : ℂ) * displacement β (n - 1) m) := by
    refine (sqSum_displacement β m').1.star.summable_mul (sqSum_succ_iff.1 ?_)
    simpa using (sqSum_displacement β m).2
  have h1 : ((√(m + 1) : ℝ) : ℂ) * gram β m' (m + 1) =
      ∑' n, star (displacement β n m') * (((√n : ℝ) : ℂ) * displacement β (n - 1) m) -
        star β * gram β m' m := by
    unfold gram
    rw [← tsum_mul_left, ← tsum_mul_left, ← hs.tsum_sub ((summable_gram β m' m).mul_left _)]
    refine tsum_congr fun n => ?_
    linear_combination star (displacement β n m') * displacement_creation β n m
  have h2 : ∑' n, star (displacement β n m') * (((√n : ℝ) : ℂ) * displacement β (n - 1) m) =
      ((√m' : ℝ) : ℂ) * gram β (m' - 1) m + star β * gram β m' m := by
    rw [hs.tsum_eq_zero_add]
    unfold gram
    rw [← tsum_mul_left, ← tsum_mul_left, ← ((summable_gram β (m' - 1) m).mul_left _).tsum_add
      ((summable_gram β m' m).mul_left _)]
    have h0 : star (displacement β 0 m') *
        (((√((0 : ℕ) : ℝ) : ℝ) : ℂ) * displacement β (0 - 1) m) = 0 := by simp
    rw [h0, zero_add]
    refine tsum_congr fun n => ?_
    have h := congrArg star (displacement_annihilation β n m')
    simp only [star_mul', star_add, RCLike.star_def, Complex.conj_ofReal] at h
    rw [Nat.add_sub_cancel]
    push_cast
    simp only [RCLike.star_def]
    linear_combination displacement β n m * h
  rw [h1, h2]
  ring

/-- **The columns of the displacement operator are orthonormal**: `D(β)† D(β) = 1`. -/
theorem displacement_orthonormal (β : ℂ) (m' m : ℕ) :
    ∑' n, star (displacement β n m') * displacement β n m = if m' = m then 1 else 0 := by
  change gram β m' m = _
  induction m generalizing m' with
  | zero =>
    rcases m' with - | m'
    · have h : ((∑' n, ‖displacement β n 0‖ ^ 2 : ℝ) : ℂ) = gram β 0 0 := by
        unfold gram
        rw [Complex.ofReal_tsum]
        refine tsum_congr fun n => ?_
        rw [mul_comm, RCLike.star_def, Complex.mul_conj']
        push_cast
        rfl
      rw [← h, (hasSum_displacement_zero β).tsum_eq]
      simp
    · have h := gram_succ β 0 m'
      simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul] at h
      have h' : gram β 0 (m' + 1) = 0 := (mul_eq_zero.1 h).resolve_left (sqrt_succ_ne_zero m')
      rw [← gram_star, h', star_zero, ite_eq_right (Nat.succ_ne_zero m')]
  | succ m ih =>
    refine mul_left_cancel₀ (sqrt_succ_ne_zero m) ?_
    rw [gram_succ, ih]
    rcases m' with - | m'
    · simp
    · by_cases h : m' = m
      · subst h
        simp
      · simp [h]

/-- The columns as vectors of `ℓ²`. -/
def column (β : ℂ) (m : ℕ) : lp (fun _ : ℕ => ℂ) 2 :=
  ⟨fun n => displacement β n m, memℓp_gen (by
    have h := (sqSum_displacement β m).1
    simpa [SqSum] using h)⟩

lemma column_orthonormal (β : ℂ) : Orthonormal ℂ (column β) := by
  rw [orthonormal_iff_ite]
  intro m' m
  rw [lp.inner_eq_tsum, ← displacement_orthonormal β m' m]
  refine tsum_congr fun n => ?_
  rw [RCLike.inner_apply', RCLike.star_def]
  rfl

/-- **Bessel's inequality** for the columns of the displacement operator. -/
theorem displacement_bessel (β : ℂ) (x : ℕ → ℂ) (F G : Finset ℕ) :
    ∑ m ∈ F, ‖∑ n ∈ G, x n * displacement β n m‖ ^ 2 ≤ ∑ n ∈ G, ‖x n‖ ^ 2 := by
  have h := (column_orthonormal β).sum_inner_products_le
    (∑ n ∈ G, lp.single (E := fun _ : ℕ => ℂ) 2 n (star (x n))) (s := F)
  have h2 := lp.norm_sum_single (E := fun _ : ℕ => ℂ) (p := 2) (by norm_num)
    (fun n => star (x n)) G
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, norm_star] at h2
  rw [h2] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun m _ => ?_) h
  rw [inner_sum, ← norm_star]
  congr 2
  rw [star_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [lp.inner_single_right, RCLike.inner_apply', star_mul', mul_comm, RCLike.star_def]
  rfl

end F17
