module

public import F17.MoreBeamSplitter
public import F17.CheckBeamSplitter

/-!
# F17, the beam splitter is orthogonal

On the block of total photon number `N` the beam splitter is `exp(π/4 G)` with `G` the real
antisymmetric block of `a† b - a b†` (`rotMat_eq_exp`). Hence `exp(t G)ᵀ = exp(-t G)`
(`rotMat_neg`) and `exp(-t G) exp(t G) = 1` (`rotMat_neg_mul`): the beam splitter is orthogonal
(`beamSplitter_orth`), and its transpose is the beam splitter of the opposite sign, which is
`(-1)^{b†b} U (-1)^{b†b}` (`beamSplitter_symm`). With the creation relations this gives the
annihilation relations `U† (a ± b) U = √2 b, √2 a` in matrix form (`beamSplitter_annihilation_plus`,
`beamSplitter_annihilation_minus`).
-/

open scoped Nat Matrix
open Polynomial NormedSpace

@[expose] public noncomputable section

namespace F17

lemma genMat_transpose (N : ℕ) : (genMat N)ᵀ = -genMat N := by
  ext k l
  simp only [Matrix.transpose_apply, Matrix.neg_apply, genMat, Matrix.of_apply, genEntry]
  split_ifs <;> first | (exfalso; omega) | ring

/-- `exp(-t G) = exp(t G)ᵀ`. -/
lemma rotMat_neg (N : ℕ) (t : ℝ) : rotMat N (-t) = (rotMat N t)ᵀ := by
  rw [rotMat_eq_exp, rotMat_eq_exp, ← Matrix.exp_transpose, Matrix.transpose_smul,
    genMat_transpose, smul_neg, neg_smul]

/-- `exp(-t G) exp(t G) = 1`. -/
lemma rotMat_neg_mul (N : ℕ) (t : ℝ) : rotMat N (-t) * rotMat N t = 1 := by
  rw [rotMat_eq_exp, rotMat_eq_exp, ← Matrix.exp_add_of_commute _ _
    (((Commute.refl (genMat N)).smul_left (-t)).smul_right t), ← add_smul, neg_add_cancel,
    zero_smul, exp_zero]

lemma rotEntry_symm (N : ℕ) (t : ℝ) (i l : Fin (N + 1)) :
    rotEntry N (-t) i l = rotEntry N t l i := by
  have h := congrFun (congrFun (rotMat_neg N t) i) l
  simpa [rotMat] using h

lemma sum_rotEntry_mul (N : ℕ) (t : ℝ) (l l' : Fin (N + 1)) :
    ∑ i : Fin (N + 1), rotEntry N t i l * rotEntry N t i l' = if l = l' then 1 else 0 := by
  have h := congrFun (congrFun (rotMat_neg_mul N t) l) l'
  simp only [Matrix.mul_apply, rotMat, Matrix.of_apply, Matrix.one_apply, rotEntry_symm] at h
  exact h

/-- **The transpose of the beam splitter** is the beam splitter of the opposite sign:
`⟨j, k| U |m, n⟩ = (-1)^{k+n} ⟨m, n| U |j, k⟩`. -/
theorem beamSplitter_symm (j k m n : ℕ) :
    beamSplitter m n j k = (-1) ^ (k + n) * beamSplitter j k m n := by
  by_cases h : m + n = j + k
  · obtain ⟨N, hN⟩ : ∃ N, N = j + k := ⟨_, rfl⟩
    have e1 := rotEntry_pi_div_four (N := N) (i := j) (l := m) (by omega) (by omega)
    have e2 := rotEntry_neg_pi_div_four (N := N) (i := m) (l := j) (by omega) (by omega)
    have e3 := rotEntry_symm N (Real.pi / 4) ⟨m, by omega⟩ ⟨j, by omega⟩
    simp only at e3
    rw [show N - m = n by omega, show N - j = k by omega] at e1 e2
    rw [← e1, ← e3, e2, beamSplitterNeg_eq]
  · rw [beamSplitter_eq_zero h, beamSplitter_eq_zero (by omega), mul_zero]

/-- **The beam splitter is orthogonal**: its columns on a block of total photon number `N` are
orthonormal. -/
theorem beamSplitter_orth (N : ℕ) {j j' : ℕ} (hj : j ≤ N) (hj' : j' ≤ N) :
    ∑ m ∈ Finset.range (N + 1),
      beamSplitter j (N - j) m (N - m) * beamSplitter j' (N - j') m (N - m) =
        if j = j' then 1 else 0 := by
  have h := sum_rotEntry_mul N (Real.pi / 4) ⟨j, by omega⟩ ⟨j', by omega⟩
  rw [Fin.sum_univ_eq_sum_range (fun i => rotEntry N (Real.pi / 4) i j *
    rotEntry N (Real.pi / 4) i j')] at h
  have h' := congrArg (fun x : ℝ => (x : ℂ)) h
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Fin.mk.injEq] at h'
  rw [← Finset.sum_congr rfl fun m hm => by
    rw [← rotEntry_pi_div_four (by simp at hm; omega) hj,
      ← rotEntry_pi_div_four (by simp at hm; omega) hj'], h']
  split_ifs <;> simp

/-- `√(m+1) ⟨m+1, n| U |j, k⟩ = (√j ⟨m, n| U |j-1, k⟩ + √k ⟨m, n| U |j, k-1⟩) / √2`. -/
lemma beamSplitter_down_left (j k m n : ℕ) :
    ((√(m + 1) : ℝ) : ℂ) * beamSplitter j k (m + 1) n =
      (((√j : ℝ) : ℂ) * beamSplitter (j - 1) k m n +
        ((√k : ℝ) : ℂ) * beamSplitter j (k - 1) m n) / (√2 : ℝ) := by
  have h := beamSplitter_creation_left m n j k
  rw [beamSplitter_symm j k (m + 1) n, beamSplitter_symm (j - 1) k m n,
    beamSplitter_symm j (k - 1) m n] at h
  rcases k with - | k
  · simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, sub_zero,
      add_zero] at h ⊢
    rcases Nat.even_or_odd (0 + n) with hp | hp <;> simp only [hp.neg_one_pow] at h
    · linear_combination h
    · linear_combination -h
  · rw [show k + 1 - 1 = k by omega, show k + 1 + n = k + n + 1 by omega, pow_succ] at h
    rw [show k + 1 - 1 = k by omega]
    rcases Nat.even_or_odd (k + n) with hp | hp <;> simp only [hp.neg_one_pow] at h
    · linear_combination -h
    · linear_combination h

/-- `√(n+1) ⟨m, n+1| U |j, k⟩ = (-√j ⟨m, n| U |j-1, k⟩ + √k ⟨m, n| U |j, k-1⟩) / √2`. -/
lemma beamSplitter_down_right (j k m n : ℕ) :
    ((√(n + 1) : ℝ) : ℂ) * beamSplitter j k m (n + 1) =
      (-(((√j : ℝ) : ℂ) * beamSplitter (j - 1) k m n) +
        ((√k : ℝ) : ℂ) * beamSplitter j (k - 1) m n) / (√2 : ℝ) := by
  have h := beamSplitter_creation_right m n j k
  rw [beamSplitter_symm j k m (n + 1), beamSplitter_symm (j - 1) k m n,
    beamSplitter_symm j (k - 1) m n] at h
  rw [show k + (n + 1) = k + n + 1 by omega, pow_succ] at h
  rcases k with - | k
  · simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, add_zero] at h ⊢
    rcases Nat.even_or_odd (0 + n) with hp | hp <;> simp only [hp.neg_one_pow] at h
    · linear_combination -h
    · linear_combination h
  · rw [show k + 1 - 1 = k by omega, show k + 1 + n = k + n + 1 by omega, pow_succ] at h
    rw [show k + 1 - 1 = k by omega]
    rcases Nat.even_or_odd (k + n) with hp | hp <;> simp only [hp.neg_one_pow] at h
    · linear_combination h
    · linear_combination -h

/-- `U† (a + b) U = √2 b`, in matrix form. -/
theorem beamSplitter_annihilation_plus (j k m n : ℕ) :
    ((√(m + 1) : ℝ) : ℂ) * beamSplitter j k (m + 1) n +
      ((√(n + 1) : ℝ) : ℂ) * beamSplitter j k m (n + 1) =
        (√2 : ℝ) * (((√k : ℝ) : ℂ) * beamSplitter j (k - 1) m n) := by
  rw [beamSplitter_down_left, beamSplitter_down_right]
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have h3 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  field_simp
  linear_combination (-(((√k : ℝ) : ℂ) * beamSplitter j (k - 1) m n)) * h3

/-- `U† (a - b) U = √2 a`, in matrix form. -/
theorem beamSplitter_annihilation_minus (j k m n : ℕ) :
    ((√(m + 1) : ℝ) : ℂ) * beamSplitter j k (m + 1) n -
      ((√(n + 1) : ℝ) : ℂ) * beamSplitter j k m (n + 1) =
        (√2 : ℝ) * (((√j : ℝ) : ℂ) * beamSplitter (j - 1) k m n) := by
  rw [beamSplitter_down_left, beamSplitter_down_right]
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have h3 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  field_simp
  linear_combination (-(((√j : ℝ) : ℂ) * beamSplitter (j - 1) k m n)) * h3

end F17
