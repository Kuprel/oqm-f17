module

public import F17.Wigner

/-!
# F17, checks of the definitions: the Wigner function

The Wigner function of `Defs.lean` is the one of the source (arXiv:2512.14831, Appendix, equation
`wigner_funcion_fock_mn`):
* for the operator `|m⟩⟨n|` with `m ≤ n` it is
  `(2/π) (-1)^m √(m!/n!) (2α)^(n-m) L_m^{(n-m)}(4|α|²) e^{-2|α|²}`, where `L_m^{(k)}` is the
  generalized Laguerre polynomial (`wigner_ketBra_laguerre`);
* for `m > n` it is given by `W_{|n⟩⟨m|} = W_{|m⟩⟨n|}^*` (`wigner_ketBra_star`);
* it is linear on matrices with finite support (`wigner_eq_sum_ketBra`).
Two examples show that the set of Wigner-positive states is neither empty nor the set of all states:
it contains the vacuum `|0⟩⟨0|` (`vacuum_wignerPositive`) but not the state `|1⟩⟨1|`
(`onePhoton_not_wignerPositive`).
-/

open scoped ComplexOrder Nat

@[expose] public noncomputable section

namespace F17

/-- The operator `|m⟩⟨n|`. -/
def ketBra (m n m' n' : ℕ) : ℂ := if m' = m ∧ n' = n then 1 else 0

/-- The generalized Laguerre polynomial `L_m^{(k)}(x) = ∑ᵢ (-1)^i (m+k choose m-i) x^i / i!`. -/
def laguerre (m k : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), (-1) ^ i * ((m + k).choose (m - i) : ℝ) * x ^ i / i !

/-- `W_{|m⟩⟨n|}(α) = (2/π) ⟨n| D(2α) (-1)^{a†a} |m⟩`. -/
lemma wigner_ketBra (m n : ℕ) (α : ℂ) :
    wigner (ketBra m n) α = 2 / Real.pi * (displacement (2 * α) n m * (-1) ^ m) := by
  unfold wigner
  congr 1
  rw [tsum_eq_single m (fun m' hm => by simp [ketBra, hm]),
    tsum_eq_single n (fun n' hn => by simp [ketBra, hn])]
  simp [ketBra]

/-- On a matrix with finite support the Wigner function is the linear extension of the functions
`W_{|m⟩⟨n|}`. -/
theorem wigner_eq_sum_ketBra (ρ : ℕ → ℕ → ℂ) (s : Finset ℕ) (hl : ∀ m ∉ s, ∀ n, ρ m n = 0)
    (hr : ∀ m, ∀ n ∉ s, ρ m n = 0) (α : ℂ) :
    wigner ρ α = ∑ m ∈ s, ∑ n ∈ s, ρ m n * wigner (ketBra m n) α := by
  rw [wigner_eq_sum ρ s hl hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [wigner_ketBra]
  ring

lemma sqrt_mul_eq_sqrt_div_mul {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) : √(B * A) = √(A / B) * B := by
  rw [show B * A = A / B * B ^ 2 by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hB.le]

/-- The matrix elements of the displacement operator in terms of Laguerre polynomials. -/
lemma displacement_laguerre (β : ℂ) (m d : ℕ) : displacement β (m + d) m =
    Real.exp (-‖β‖ ^ 2 / 2) * ((√((m ! : ℝ) / (m + d)!) : ℝ) * β ^ d *
      (laguerre m d (‖β‖ ^ 2) : ℝ)) := by
  unfold displacement laguerre
  congr 1
  rw [Nat.min_eq_right (Nat.le_add_right m d), ← Finset.sum_range_reflect]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have e2 : i + k + d - k = d + i := by omega
  have e3 : i + k - k = i := by omega
  have e4 : i + k - i = k := by omega
  have h1 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h2 : (i ! : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h3 : ((d + i)! : ℂ) ≠ 0 := by exact_mod_cast (d + i).factorial_ne_zero
  have hn : β * star β = (‖β‖ : ℂ) ^ 2 := Complex.mul_conj' β
  rw [e4, e2, e3, Nat.cast_choose ℂ (show k ≤ i + k + d by omega), e2,
    sqrt_mul_eq_sqrt_div_mul (by positivity) (by positivity), ← hn, pow_add]
  push_cast
  rw [neg_pow (star β), mul_pow]
  field_simp

/-- **The source's formula for the Wigner function of `|m⟩⟨n|`**, `m ≤ n`. -/
theorem wigner_ketBra_laguerre {m n : ℕ} (h : m ≤ n) (α : ℂ) :
    wigner (ketBra m n) α = 2 / Real.pi * (-1) ^ m * (√((m ! : ℝ) / n !) : ℝ) *
      (2 * α) ^ (n - m) * (laguerre m (n - m) (4 * ‖α‖ ^ 2) : ℝ) *
        Real.exp (-2 * ‖α‖ ^ 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have e : ‖2 * α‖ ^ 2 = 4 * ‖α‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_ofNat]; norm_num
  rw [wigner_ketBra, displacement_laguerre, e, Nat.add_sub_cancel_left,
    show -(4 * ‖α‖ ^ 2) / 2 = -2 * ‖α‖ ^ 2 by ring]
  ring

/-- `⟨n|D(β)|m⟩^* = (-1)^(m+n) ⟨m|D(β)|n⟩`, that is `D(β)† = D(-β)`. -/
lemma displacement_star (β : ℂ) (m n : ℕ) :
    star (displacement β n m) = (-1) ^ (m + n) * displacement β m n := by
  unfold displacement
  rw [star_mul', star_sum, mul_left_comm]
  congr 1
  · rw [RCLike.star_def, Complex.conj_ofReal]
  rw [min_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ m by omega)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
  rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, mul_comm ((k + p)! : ℝ),
    show k + p + (k + q) = 2 * k + (p + q) by ring, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  simp only [star_mul', star_pow, star_neg, star_star, star_div₀, star_natCast]
  rw [RCLike.star_def, Complex.conj_ofReal, neg_pow β, neg_pow ((starRingEnd ℂ) β), pow_add]
  have hq : ((-1 : ℂ) ^ q) * (-1) ^ q = 1 := by rw [← mul_pow]; simp
  linear_combination (-(((√((k + q)! * (k + p)!) : ℝ) : ℂ) / (k ! * q ! * p !) *
    (starRingEnd ℂ) β ^ q * ((-1) ^ p * β ^ p))) * hq

/-- `W_{|n⟩⟨m|} = W_{|m⟩⟨n|}^*`. -/
theorem wigner_ketBra_star (m n : ℕ) (α : ℂ) :
    wigner (ketBra n m) α = star (wigner (ketBra m n) α) := by
  have hm : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  have hc : star (2 / (Real.pi : ℂ)) = 2 / Real.pi := by
    rw [star_div₀, RCLike.star_def, Complex.conj_ofReal, Complex.conj_ofNat]
  rw [wigner_ketBra, wigner_ketBra, star_mul', star_mul', displacement_star, hc, star_pow, star_neg,
    star_one, pow_add]
  linear_combination (-(2 / (Real.pi : ℂ) * (displacement (2 * α) m n * (-1) ^ n))) * hm

/-! ### The set of Wigner-positive states is neither empty nor everything -/

/-- The operator `|N⟩⟨N|` is a state. -/
lemma isState_ketBra (N : ℕ) : IsState (ketBra N N) := by
  refine ⟨fun v => ?_, ?_⟩
  · have : ∑ m ∈ v.support, ∑ n ∈ v.support, star (v m) * ketBra N N m n * v n
        = star (v N) * v N := by
      by_cases h : N ∈ v.support
      · rw [Finset.sum_eq_single_of_mem N h (fun m _ hm => by simp [ketBra, hm]),
          Finset.sum_eq_single_of_mem N h (fun n _ hn => by simp [ketBra, hn])]
        simp [ketBra]
      · have h0 : v N = 0 := by simpa using h
        rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n _ => ?_
        have : m ≠ N := fun e => h (e ▸ hm)
        simp [ketBra, this]
    rw [this]
    exact star_mul_self_nonneg _
  · have : (fun n => ketBra N N n n) = fun n => if n = N then (1 : ℂ) else 0 := by
      ext n; simp [ketBra]
    rw [this]
    exact hasSum_ite_eq N 1

/-- The vacuum is a Wigner-positive state. -/
theorem vacuum_wignerPositive : ketBra 0 0 ∈ WignerPositive := by
  refine ⟨isState_ketBra 0, fun α => ?_⟩
  have h : wigner (ketBra 0 0) α = ((2 / Real.pi * Real.exp (-2 * ‖α‖ ^ 2) : ℝ) : ℂ) := by
    rw [wigner_ketBra_laguerre le_rfl]
    simp [laguerre]
  rw [h, Complex.zero_le_real]
  have := Real.pi_pos
  positivity

/-- The one-photon state is a state, but it is not Wigner-positive: `W(0) = -2/π`. -/
theorem onePhoton_not_wignerPositive :
    IsState (ketBra 1 1) ∧ wigner (ketBra 1 1) 0 = ((-(2 / Real.pi) : ℝ) : ℂ) ∧
      ketBra 1 1 ∉ WignerPositive := by
  have h : wigner (ketBra 1 1) 0 = ((-(2 / Real.pi) : ℝ) : ℂ) := by
    rw [wigner_ketBra]
    simp [displacement, Finset.sum_range_succ]
  refine ⟨isState_ketBra 1, h, fun hW => ?_⟩
  have h0 := hW.2 0
  rw [h, Complex.zero_le_real] at h0
  have := Real.pi_pos
  have : 0 < 2 / Real.pi := by positivity
  linarith

end F17
