module

public import F17.Wigner

/-!
# F17: the two Wigner-positive states around the beam-splitter state

Write `T = 1 + a²`, and let `S = T² σ` be the unnormalized beam-splitter state of the family. The
perturbation is `H = 2|0⟩⟨0| + 4|1⟩⟨1| + 2|2⟩⟨2| - √6 (|0⟩⟨4| + |4⟩⟨0|)`, of trace `8`. With
`z = 2α = u + iv`, `r = u² + v²` and `q = 1 - r + r²/8`, the Wigner functions of `S` and `H` are,
up to the same Gaussian factor, `(1 - a² q)² + (a²/2) (2uv)²` and `2 (2uv)²`. So the operators
`pert a e = (S + e (H - (8/T²) S)) / T²`, all of trace one, stay Wigner-positive states when `|e|`
is small: `|e| ≤ a⁶ / (100 T²)` is enough (`pert_mem`). They lie on a line through `σ = pert a 0`.
-/

@[expose] public noncomputable section

namespace F17

/-- The operator `(S + e (H - (8/T²) S)) / T²`, where `T = 1 + a²`. -/
def pert (a e : ℝ) : ℕ → ℕ → ℂ :=
  blockMat (((1 - 8 * e / (1 + a ^ 2) ^ 2) * (1 + 3 * a ^ 4 / 8) + 2 * e) / (1 + a ^ 2) ^ 2)
    (((1 - 8 * e / (1 + a ^ 2) ^ 2) * (2 * a ^ 2) + 4 * e) / (1 + a ^ 2) ^ 2)
    (((1 - 8 * e / (1 + a ^ 2) ^ 2) * (a ^ 4 / 4) + 2 * e) / (1 + a ^ 2) ^ 2)
    ((1 - 8 * e / (1 + a ^ 2) ^ 2) * (3 * a ^ 4 / 8) / (1 + a ^ 2) ^ 2)
    (-((1 - 8 * e / (1 + a ^ 2) ^ 2) * (a ^ 2 / 4) + e) / (1 + a ^ 2) ^ 2)

/-- The beam-splitter state is the unperturbed operator. -/
theorem beamSplitterState_eq_pert (a : ℝ) :
    beamSplitterState (evenState a) (evenState (-a)) = pert a 0 := by
  rw [beamSplitterState_family, pert]
  simp

/-- The Wigner function of `pert a e` is a sum of two squares when `e` is small. -/
lemma wignerPoly_pert (l e a T u v : ℝ) :
    wignerPoly ((l * (1 + 3 * a ^ 4 / 8) + 2 * e) / T ^ 2) ((l * (2 * a ^ 2) + 4 * e) / T ^ 2)
      ((l * (a ^ 4 / 4) + 2 * e) / T ^ 2) (l * (3 * a ^ 4 / 8) / T ^ 2)
      (-(l * (a ^ 2 / 4) + e) / T ^ 2) u v =
    (l * (1 - a ^ 2 * (1 - (u ^ 2 + v ^ 2) + (u ^ 2 + v ^ 2) ^ 2 / 8)) ^ 2 +
      (l * (a ^ 2 / 2) + 2 * e) * (2 * u * v) ^ 2) / T ^ 2 := by
  unfold wignerPoly
  ring

/-- The bounds on `e` that the proof uses. -/
lemma pert_bounds {a e : ℝ} (he : |e| * (100 * (1 + a ^ 2) ^ 2) ≤ a ^ 6) :
    100 * |e| ≤ a ^ 2 ∧ 100 * |e| ≤ a ^ 4 ∧ 100 * |e| ≤ a ^ 6 ∧
      |8 * e / (1 + a ^ 2) ^ 2| ≤ 8 / 100 := by
  have ht : 0 ≤ a ^ 2 := by positivity
  have hT : 0 < (1 + a ^ 2) ^ 2 := by positivity
  have h1 : 100 * |e| ≤ a ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hT
    nlinarith [mul_nonneg ht ht, mul_nonneg ht (mul_nonneg ht ht)]
  have h2 : 100 * |e| ≤ a ^ 4 := by
    refine le_of_mul_le_mul_right ?_ hT
    nlinarith [mul_nonneg ht ht, mul_nonneg ht (mul_nonneg ht ht),
      mul_nonneg (mul_nonneg ht ht) (mul_nonneg ht ht)]
  have h3 : 100 * |e| ≤ a ^ 6 := by
    refine le_of_mul_le_mul_right ?_ hT
    nlinarith [mul_nonneg ht ht, mul_nonneg ht (mul_nonneg ht ht),
      mul_nonneg (mul_nonneg ht ht) (mul_nonneg ht ht),
      mul_nonneg (mul_nonneg ht ht) (mul_nonneg ht (mul_nonneg ht ht))]
  refine ⟨h1, h2, h3, ?_⟩
  rw [abs_div, abs_mul, abs_of_pos hT, abs_of_pos (by norm_num : (0 : ℝ) < 8),
    div_le_div_iff₀ hT (by norm_num)]
  nlinarith

/-- The determinant of the `{0, 4}` block stays nonnegative. -/
lemma pert_block {a e l : ℝ} (h2 : 100 * |e| ≤ a ^ 4) (h3 : 100 * |e| ≤ a ^ 6)
    (hl : 92 / 100 ≤ l) :
    6 * (l * (a ^ 2 / 4) + e) ^ 2 ≤ (l * (1 + 3 * a ^ 4 / 8) + 2 * e) * (l * (3 * a ^ 4 / 8)) := by
  have hl0 : 0 ≤ l := by linarith
  have h8 : 0 ≤ a ^ 8 := by positivity
  have k1 : |e| * a ^ 2 ≤ a ^ 8 / 100 := by
    have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ a ^ 2)
    linarith [show a ^ 6 * a ^ 2 = a ^ 8 by ring]
  have k2 : |e| * a ^ 4 ≤ a ^ 8 / 100 := by
    have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ a ^ 4)
    linarith [show a ^ 4 * a ^ 4 = a ^ 8 by ring]
  have k3 : e ^ 2 ≤ a ^ 8 / 10000 := by
    have := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, sq_abs] at this
    linarith [show (a ^ 4) ^ 2 = a ^ 8 by ring]
  have k4 : -(a ^ 8 * (15 / 400)) ≤ e * (3 * a ^ 4 / 4 - 3 * a ^ 2) := by
    have i1 : -(|e| * a ^ 4) ≤ e * a ^ 4 := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le e) (by positivity : 0 ≤ a ^ 4)
      linarith
    have i2 : e * a ^ 2 ≤ |e| * a ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self e) (by positivity)
    linarith
  have k5 := mul_le_mul_of_nonneg_left k4 hl0
  have k6 : 92 / 100 * (l * a ^ 8) ≤ l * (l * a ^ 8) :=
    mul_le_mul_of_nonneg_right hl (by positivity)
  have k7 : 92 / 100 * a ^ 8 ≤ l * a ^ 8 := mul_le_mul_of_nonneg_right hl h8
  have e1 : (l * (1 + 3 * a ^ 4 / 8) + 2 * e) * (l * (3 * a ^ 4 / 8)) -
      6 * (l * (a ^ 2 / 4) + e) ^ 2 =
      9 / 64 * (l * (l * a ^ 8)) + l * (e * (3 * a ^ 4 / 4 - 3 * a ^ 2)) - 6 * e ^ 2 := by
    ring
  linarith

/-- For small `e` the perturbed operator is a Wigner-positive state. -/
theorem pert_mem {a e : ℝ} (ha : 0 < a) (he : |e| * (100 * (1 + a ^ 2) ^ 2) ≤ a ^ 6) :
    pert a e ∈ WignerPositive := by
  obtain ⟨h1, h2, h3, hl⟩ := pert_bounds he
  have hT : 0 < (1 + a ^ 2) ^ 2 := by positivity
  have htr : (1 - 8 * e / (1 + a ^ 2) ^ 2) * (1 + a ^ 2) ^ 2 + 8 * e = (1 + a ^ 2) ^ 2 := by
    field_simp
    ring
  unfold pert
  generalize 8 * e / (1 + a ^ 2) ^ 2 = d at *
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  obtain ⟨l, rfl⟩ : ∃ l, d = 1 - l := ⟨1 - d, by ring⟩
  rw [sub_sub_cancel] at *
  have ha2 : 0 < a ^ 2 := by positivity
  have ha4 : 0 < a ^ 4 := by positivity
  have hle := le_abs_self e
  have hge := neg_abs_le e
  have hl0 : 92 / 100 ≤ l := by linarith
  refine ⟨isState_blockMat ?_ ?_ ?_ ?_ ?_, wigner_blockMat_nonneg fun u v => ?_⟩
  · refine div_pos ?_ hT
    nlinarith
  · refine div_nonneg ?_ hT.le
    nlinarith
  · refine div_nonneg ?_ hT.le
    nlinarith
  · rw [neg_div, neg_sq, div_pow, div_mul_div_comm, ← mul_div_assoc, ← sq ((1 + a ^ 2) ^ 2)]
    exact div_le_div_of_nonneg_right (pert_block h2 h3 hl0) (by positivity)
  · rw [← add_div, ← add_div, ← add_div, div_eq_one_iff_eq hT.ne']
    linear_combination htr
  · rw [wignerPoly_pert]
    refine div_nonneg (add_nonneg (by positivity) (mul_nonneg ?_ (sq_nonneg _))) hT.le
    nlinarith

/-- The perturbed operators lie on a line through the beam-splitter state. -/
theorem pert_midpoint (a e : ℝ) : pert a 0 = (1 / 2 : ℝ) • (pert a e + pert a (-e)) := by
  funext m n
  simp only [Pi.smul_apply, Pi.add_apply]
  unfold pert blockMat
  split <;> simp
  all_goals ring

/-- The perturbed operators are supported on the Fock levels up to `4`. -/
lemma pert_support (a e : ℝ) {m n : ℕ} (h : 4 < m ∨ 4 < n) : pert a e m n = 0 := by
  have hl : ∀ k : ℕ, 4 < k → k ∉ levels := fun k hk => by
    simp only [levels, Finset.mem_insert, Finset.mem_singleton]
    omega
  rcases h with h | h
  · exact blockMat_left _ _ _ _ _ (hl m h) n
  · exact blockMat_right _ _ _ _ _ m (hl n h)

/-- The two perturbed operators differ in the `|4⟩⟨4|` entry. -/
theorem pert_ne {a e : ℝ} (ha : 0 < a) (he : 0 < e) : pert a e ≠ pert a (-e) := by
  intro h
  have h44 := congrFun (congrFun h 4) 4
  simp only [pert, blockMat, Complex.ofReal_inj] at h44
  have hT : 0 < (1 + a ^ 2) ^ 2 := by positivity
  have h1 := (div_left_inj₀ hT.ne').1 h44
  have h2 := mul_right_cancel₀ (by positivity : (3 * a ^ 4 / 8) ≠ 0) h1
  have h3 : 0 < 8 * e / (1 + a ^ 2) ^ 2 := by positivity
  have h4 : 8 * -e / (1 + a ^ 2) ^ 2 = -(8 * e / (1 + a ^ 2) ^ 2) := by ring
  rw [h4] at h2
  linarith

end F17
