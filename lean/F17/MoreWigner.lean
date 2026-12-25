module

public import F17.DefsMore
public import F17.CheckWigner
public import F17.CheckConvex

/-!
# F17, the Wigner function is `(2/π) Tr[ρ Π(α)]`

The rows and the columns of `displacement α` are square-summable (`sqSum_row_displacement`,
and `sqSum_displacement` of `F17/CheckColumns.lean`), so the matrix products below converge.

* `displacement_mul_self`: `D(α) D(α) = D(2α)`. The product satisfies the vacuum value and the two
  ladder relations of `D(2α)`, which determine it (`displacement_unique`).
* `displacedParity_eq`: `D(α) (-1)^{a†a} D(α)† = D(2α) (-1)^{a†a}`, from the group law and
  `D(α)† = (-1)^{a†a} D(α) (-1)^{a†a}` (`displacement_star`).
* `wignerIsTrace`: hence the Fock series of `wigner` is `(2/π) Tr[ρ Π(α)]`, a finite sum, for
  matrices of finite support. For every state see `F17/MoreTrace.lean`.
-/

open scoped ComplexOrder Nat

@[expose] public noncomputable section

namespace F17

/-! ### Rows and products of displacement operators -/

lemma norm_displacement_symm (β : ℂ) (m k : ℕ) :
    ‖displacement β m k‖ = ‖displacement β k m‖ := by
  rw [← norm_star (displacement β k m), displacement_star, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul]

/-- The rows of `D(β)` are square-summable. -/
lemma sqSum_row_displacement (β : ℂ) (m : ℕ) : SqSum fun k => displacement β m k :=
  Summable.congr (sqSum_displacement β m).1 fun k => by rw [norm_displacement_symm]

lemma summable_displacement_mul (α β : ℂ) (m n : ℕ) :
    Summable fun k => displacement α m k * displacement β k n :=
  (sqSum_row_displacement α m).summable_mul (sqSum_displacement β n).1

/-- `⟨0|D(α)|k⟩ ⟨k|D(α)|0⟩ = e^{-|α|²} (-|α|²)^k / k!`. -/
lemma displacement_zero_mul (α : ℂ) (k : ℕ) :
    displacement α 0 k * displacement α k 0 =
      ((Real.exp (-‖α‖ ^ 2) * ((-‖α‖ ^ 2) ^ k / k !) : ℝ) : ℂ) := by
  have h := displacement_star α 0 k
  rw [zero_add] at h
  have h1 : displacement α 0 k = (-1) ^ k * star (displacement α k 0) := by
    rw [h, ← mul_assoc, ← mul_pow]
    simp
  rw [h1, mul_assoc, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    norm_sq_displacement_zero, neg_pow (‖α‖ ^ 2)]
  push_cast
  ring

/-- **The group law** `D(α) D(α) = D(2α)`, in matrix elements. -/
theorem displacement_mul_self (α : ℂ) (m n : ℕ) :
    ∑' k, displacement α m k * displacement α k n = displacement (2 * α) m n := by
  set F : ℕ → ℕ → ℂ := fun m n => ∑' k, displacement α m k * displacement α k n with hF
  have hs : ∀ m n, HasSum (fun k => displacement α m k * displacement α k n) (F m n) :=
    fun m n => (summable_displacement_mul α α m n).hasSum
  suffices h : F = displacement (2 * α) from congrFun (congrFun h m) n
  refine displacement_unique (2 * α) F ?_ ?_ ?_
  · have h := (NormedSpace.expSeries_div_hasSum_exp (-‖α‖ ^ 2 : ℝ)).mul_left (Real.exp (-‖α‖ ^ 2))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
    have h' := (Complex.hasSum_ofReal.2 h).congr_fun fun k => displacement_zero_mul α k
    rw [(hs 0 0).unique h']
    congr 2
    rw [norm_mul, Complex.norm_ofNat]
    ring
  · intro m n
    have h1 : HasSum (fun k : ℕ => ((√k : ℝ) : ℂ) * displacement α m (k - 1) * displacement α k n)
        (((√(m + 1) : ℝ) : ℂ) * F (m + 1) n - α * F m n) := by
      refine (((hs (m + 1) n).mul_left ((√(m + 1) : ℝ) : ℂ)).sub ((hs m n).mul_left α)).congr_fun
        fun k => ?_
      linear_combination (-displacement α k n) * displacement_annihilation α m k
    have h2 : HasSum (fun j : ℕ =>
        ((√(j + 1) : ℝ) : ℂ) * displacement α m j * displacement α (j + 1) n)
        (((√(m + 1) : ℝ) : ℂ) * F (m + 1) n - α * F m n) := by
      have := (hasSum_nat_add_iff' 1).2 h1
      simpa using this
    have h3 : HasSum (fun j : ℕ =>
        ((√(j + 1) : ℝ) : ℂ) * displacement α m j * displacement α (j + 1) n)
        (((√n : ℝ) : ℂ) * F m (n - 1) + α * F m n) := by
      refine (((hs m (n - 1)).mul_left ((√n : ℝ) : ℂ)).add ((hs m n).mul_left α)).congr_fun
        fun j => ?_
      linear_combination (displacement α m j) * displacement_annihilation α j n
    have := h2.unique h3
    linear_combination this
  · intro m n
    have h1 : HasSum (fun k : ℕ => ((√k : ℝ) : ℂ) * displacement α m k * displacement α (k - 1) n)
        (((√(n + 1) : ℝ) : ℂ) * F m (n + 1) + star α * F m n) := by
      refine (((hs m (n + 1)).mul_left ((√(n + 1) : ℝ) : ℂ)).add
        ((hs m n).mul_left (star α))).congr_fun fun k => ?_
      linear_combination (-displacement α m k) * displacement_creation α k n
    have h2 : HasSum (fun j : ℕ =>
        ((√(j + 1) : ℝ) : ℂ) * displacement α m (j + 1) * displacement α j n)
        (((√(n + 1) : ℝ) : ℂ) * F m (n + 1) + star α * F m n) := by
      have := (hasSum_nat_add_iff' 1).2 h1
      simpa using this
    have h3 : HasSum (fun j : ℕ =>
        ((√(j + 1) : ℝ) : ℂ) * displacement α m (j + 1) * displacement α j n)
        (((√m : ℝ) : ℂ) * F (m - 1) n - star α * F m n) := by
      refine (((hs (m - 1) n).mul_left ((√m : ℝ) : ℂ)).sub ((hs m n).mul_left (star α))).congr_fun
        fun j => ?_
      linear_combination (displacement α j n) * displacement_creation α m j
    have := h2.unique h3
    rw [star_mul', star_ofNat]
    linear_combination this

/-! ### The displaced parity -/

lemma displacedParity_term (α : ℂ) (m n k : ℕ) :
    displacement α m k * (-1) ^ k * star (displacement α n k) =
      (-1) ^ n * (displacement α m k * displacement α k n) := by
  rw [displacement_star, pow_add]
  have h : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  linear_combination ((-1) ^ n * (displacement α m k * displacement α k n)) * h

lemma hasSum_displacedParity (α : ℂ) (m n : ℕ) :
    HasSum (fun k => displacement α m k * (-1) ^ k * star (displacement α n k))
      (displacedParity α m n) := by
  refine Summable.hasSum ?_
  refine ((summable_displacement_mul α α m n).mul_left ((-1) ^ n)).congr fun k => ?_
  rw [displacedParity_term]

/-- `D(α) (-1)^{a†a} D(α)† = D(2α) (-1)^{a†a}`. -/
theorem displacedParity_eq (α : ℂ) (m n : ℕ) :
    displacedParity α m n = displacement (2 * α) m n * (-1) ^ n := by
  unfold displacedParity
  simp_rw [displacedParity_term]
  rw [tsum_mul_left, displacement_mul_self, mul_comm]

/-- **Item 4.** The Wigner function is `(2/π) Tr[ρ Π(α)]`. -/
theorem wignerIsTrace : WignerIsTrace := by
  refine ⟨hasSum_displacedParity, displacedParity_eq, fun ρ s hs α => ?_⟩
  have hl : ∀ m ∉ s, ∀ n, ρ m n = 0 := fun m hm n => by
    by_contra h
    exact hm (hs m n h).1
  have hr : ∀ m, ∀ n ∉ s, ρ m n = 0 := fun m n hn => by
    by_contra h
    exact hn (hs m n h).2
  rw [wigner_eq_sum ρ s hl hr]
  simp_rw [displacedParity_eq]

end F17
