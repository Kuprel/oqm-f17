module

public import F17.Output

/-!
# F17: states and Wigner functions supported on the Fock levels 0, 1, 2, 4

For the matrices `blockMat p₀ p₁ p₂ p₄ y` all infinite sums are finite. This file shows:

* `wigner_blockMat`: with `z = 2α = u + iv` the Wigner function is `(2/π) e^{-|z|²/2}` times a real
  polynomial `wignerPoly` in `u` and `v`;
* `isState_blockMat`: the matrix is a state when `p₀ > 0`, `p₁, p₂ ≥ 0`, `6 y² ≤ p₀ p₄` and the
  diagonal sums to one.
-/

open scoped ComplexOrder Nat

@[expose] public noncomputable section

namespace F17

/-! ### The displacement operator on the levels -/

/-- The diagonal matrix elements depend on `|β|²` only. -/
lemma displacement_self (β : ℂ) (n : ℕ) : displacement β n n = Real.exp (-‖β‖ ^ 2 / 2) *
    ∑ k ∈ Finset.range (n + 1),
      (n ! : ℂ) / (k ! * (n - k)! * (n - k)!) * (-(β * star β)) ^ (n - k) := by
  unfold displacement
  rw [min_self, Real.sqrt_mul_self (by positivity)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ← mul_pow, mul_neg]
  push_cast
  rfl

lemma displacement_four_zero (β : ℂ) :
    displacement β 4 0 = Real.exp (-‖β‖ ^ 2 / 2) * ((√24 : ℝ) / 24 * β ^ 4) := by
  simp [displacement, Nat.factorial]

lemma displacement_zero_four (β : ℂ) :
    displacement β 0 4 = Real.exp (-‖β‖ ^ 2 / 2) * ((√24 : ℝ) / 24 * star β ^ 4) := by
  have h : (-star β) ^ 4 = star β ^ 4 := by ring
  rw [← h]
  simp [displacement, Nat.factorial]

lemma mul_star_eq (β : ℂ) : β * star β = ((β.re ^ 2 + β.im ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_apply]
  ring_nf

lemma pow_four_add_star (β : ℂ) : β ^ 4 + star β ^ 4 =
    ((2 * (β.re ^ 4 - 6 * β.re ^ 2 * β.im ^ 2 + β.im ^ 4) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [pow_succ]
    ring
  · simp [pow_succ]
    ring

/-! ### The Wigner function -/

/-- For a matrix with finite support the Wigner function is a finite sum. -/
lemma wigner_eq_sum (ρ : ℕ → ℕ → ℂ) (s : Finset ℕ) (hl : ∀ m ∉ s, ∀ n, ρ m n = 0)
    (hr : ∀ m, ∀ n ∉ s, ρ m n = 0) (α : ℂ) : wigner ρ α =
      2 / Real.pi * ∑ m ∈ s, ∑ n ∈ s, ρ m n * (displacement (2 * α) n m * (-1) ^ m) := by
  unfold wigner
  congr 1
  rw [tsum_eq_sum (s := s) (fun m hm => by simp [hl m hm])]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact tsum_eq_sum (fun n hn => by simp [hr m n hn])

/-- The Wigner function of `blockMat p₀ p₁ p₂ p₄ y` at `α = (u + iv)/2`, without the Gaussian factor
`(2/π) e^{-(u² + v²)/2}`. -/
def wignerPoly (p₀ p₁ p₂ p₄ y u v : ℝ) : ℝ :=
  p₀ + p₁ * ((u ^ 2 + v ^ 2) - 1) + p₂ * (1 - 2 * (u ^ 2 + v ^ 2) + (u ^ 2 + v ^ 2) ^ 2 / 2) +
    p₄ * (1 - 4 * (u ^ 2 + v ^ 2) + 3 * (u ^ 2 + v ^ 2) ^ 2 - 2 / 3 * (u ^ 2 + v ^ 2) ^ 3 +
      (u ^ 2 + v ^ 2) ^ 4 / 24) +
    y * (u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4)

/-- The Wigner function of the matrices supported on the levels `0, 1, 2, 4`. -/
theorem wigner_blockMat (p₀ p₁ p₂ p₄ y : ℝ) (α : ℂ) : wigner (blockMat p₀ p₁ p₂ p₄ y) α =
    ((2 / Real.pi * (Real.exp (-‖2 * α‖ ^ 2 / 2) *
      wignerPoly p₀ p₁ p₂ p₄ y (2 * α).re (2 * α).im) : ℝ) : ℂ) := by
  have h6 : ((√6 : ℝ) : ℂ) ^ 2 = 6 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [wigner_eq_sum _ levels (fun m hm n => blockMat_left _ _ _ _ _ hm n)
    (fun m n hn => blockMat_right _ _ _ _ _ m hn)]
  generalize 2 * α = β
  have h4 := pow_four_add_star β
  have hr := mul_star_eq β
  simp only [sum_levels, blockMat, zero_mul, add_zero, zero_add]
  rw [displacement_four_zero, displacement_zero_four, displacement_self, displacement_self,
    displacement_self, displacement_self, hr, sqrt_twentyfour]
  unfold wignerPoly
  rw [RCLike.star_def] at h4
  push_cast at h4
  simp [Finset.sum_range_succ, Nat.factorial]
  linear_combination (Complex.exp (-(‖β‖ : ℂ) ^ 2 / 2) * y / 2) * h4 +
    (Complex.exp (-(‖β‖ : ℂ) ^ 2 / 2) * y * (β ^ 4 + (starRingEnd ℂ) β ^ 4) / 12) * h6

/-- The Wigner function is nonnegative as soon as the polynomial is. -/
lemma wigner_blockMat_nonneg {p₀ p₁ p₂ p₄ y : ℝ}
    (h : ∀ u v, 0 ≤ wignerPoly p₀ p₁ p₂ p₄ y u v) (α : ℂ) :
    0 ≤ wigner (blockMat p₀ p₁ p₂ p₄ y) α := by
  rw [wigner_blockMat, Complex.zero_le_real]
  have := Real.pi_pos
  have := h (2 * α).re (2 * α).im
  positivity

/-! ### Positivity and trace -/

/-- A double sum may be restricted to any finite set that carries the summand. -/
lemma sum_sum_eq {s t : Finset ℕ} {f : ℕ → ℕ → ℂ} (h1 : ∀ m ∉ s, ∀ n, f m n = 0)
    (h2 : ∀ m, ∀ n ∉ s, f m n = 0) (h3 : ∀ m ∉ t, ∀ n, f m n = 0)
    (h4 : ∀ m, ∀ n ∉ t, f m n = 0) :
    ∑ m ∈ s, ∑ n ∈ s, f m n = ∑ m ∈ t, ∑ n ∈ t, f m n := by
  have key : ∀ s' : Finset ℕ, s' ⊆ s ∪ t → (∀ m ∉ s', ∀ n, f m n = 0) →
      (∀ m, ∀ n ∉ s', f m n = 0) →
      ∑ m ∈ s', ∑ n ∈ s', f m n = ∑ m ∈ s ∪ t, ∑ n ∈ s ∪ t, f m n := by
    intro s' hs ha hb
    rw [Finset.sum_subset hs (fun m _ hm => Finset.sum_eq_zero fun n _ => ha m hm n)]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_subset hs (fun n _ hn => hb m n hn)
  rw [key s Finset.subset_union_left h1 h2, key t Finset.subset_union_right h3 h4]

/-- The quadratic form of `blockMat` is real. -/
lemma quadForm_blockMat (p₀ p₁ p₂ p₄ y : ℝ) (v : ℕ →₀ ℂ) :
    ∑ m ∈ v.support, ∑ n ∈ v.support, star (v m) * blockMat p₀ p₁ p₂ p₄ y m n * v n =
      ((p₀ * ((v 0).re ^ 2 + (v 0).im ^ 2) + p₁ * ((v 1).re ^ 2 + (v 1).im ^ 2) +
        p₂ * ((v 2).re ^ 2 + (v 2).im ^ 2) + p₄ * ((v 4).re ^ 2 + (v 4).im ^ 2) +
        2 * (√6 * y) * ((v 0).re * (v 4).re + (v 0).im * (v 4).im) : ℝ) : ℂ) := by
  rw [sum_sum_eq (t := levels) (f := fun m n => star (v m) * blockMat p₀ p₁ p₂ p₄ y m n * v n)
    (fun m hm n => by rw [Finsupp.notMem_support_iff.1 hm]; simp)
    (fun m n hn => by rw [Finsupp.notMem_support_iff.1 hn]; simp)
    (fun m hm n => by rw [blockMat_left _ _ _ _ _ hm]; simp)
    (fun m n hn => by rw [blockMat_right _ _ _ _ _ m hn]; simp)]
  simp only [sum_levels, blockMat, mul_zero, zero_mul, add_zero, zero_add]
  apply Complex.ext
  · simp [sq]
    ring
  · simp [sq]
    ring

/-- A sufficient condition for `blockMat` to be a state. -/
theorem isState_blockMat {p₀ p₁ p₂ p₄ y : ℝ} (h0 : 0 < p₀) (h1 : 0 ≤ p₁) (h2 : 0 ≤ p₂)
    (h4 : 6 * y ^ 2 ≤ p₀ * p₄) (htr : p₀ + p₁ + p₂ + p₄ = 1) :
    IsState (blockMat p₀ p₁ p₂ p₄ y) := by
  have h6 : (√6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  refine ⟨fun v => ?_, ?_⟩
  · rw [quadForm_blockMat, Complex.zero_le_real]
    have hb : 0 ≤ p₀ * ((v 0).re ^ 2 + (v 0).im ^ 2) + p₄ * ((v 4).re ^ 2 + (v 4).im ^ 2) +
        2 * (√6 * y) * ((v 0).re * (v 4).re + (v 0).im * (v 4).im) := by
      refine nonneg_of_mul_nonneg_right (a := p₀) ?_ h0
      have e : p₀ * (p₀ * ((v 0).re ^ 2 + (v 0).im ^ 2) + p₄ * ((v 4).re ^ 2 + (v 4).im ^ 2) +
          2 * (√6 * y) * ((v 0).re * (v 4).re + (v 0).im * (v 4).im)) =
          (p₀ * (v 0).re + √6 * y * (v 4).re) ^ 2 + (p₀ * (v 0).im + √6 * y * (v 4).im) ^ 2 +
          (p₀ * p₄ - 6 * y ^ 2) * ((v 4).re ^ 2 + (v 4).im ^ 2) := by
        linear_combination (y ^ 2 * ((v 4).re ^ 2 + (v 4).im ^ 2)) * (-h6)
      rw [e]
      have : 0 ≤ p₀ * p₄ - 6 * y ^ 2 := by linarith
      positivity
    have h1' : 0 ≤ p₁ * ((v 1).re ^ 2 + (v 1).im ^ 2) := by positivity
    have h2' : 0 ≤ p₂ * ((v 2).re ^ 2 + (v 2).im ^ 2) := by positivity
    linarith
  · have h : HasSum (fun n => blockMat p₀ p₁ p₂ p₄ y n n)
        (∑ n ∈ levels, blockMat p₀ p₁ p₂ p₄ y n n) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => blockMat_left _ _ _ _ _ hn n)
    have e : ∑ n ∈ levels, blockMat p₀ p₁ p₂ p₄ y n n = 1 := by
      simp only [sum_levels, blockMat]
      rw [← Complex.ofReal_one, ← htr]
      push_cast
      ring
    rwa [e] at h

end F17
