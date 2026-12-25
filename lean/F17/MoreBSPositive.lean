module

public import F17.MoreUnitary
public import F17.Wigner
public import F17.CheckDisplacement
public import F17.CheckWigner

/-!
# F17, beam-splitter states are Wigner-positive

Let `ψ`, `χ` be Fock-bounded pure states and `σ = Tr₂[U (|ψ⟩⟨ψ| ⊗ |χ⟩⟨χ|) U†]`.

*`σ` is a state* (`isState_beamSplitterState`): its quadratic form is a sum of squares, and its
trace is `‖ψ‖² ‖χ‖² = 1` because the beam splitter is orthogonal (`beamSplitter_orth_full`).

*Its Wigner function is `(2/π) |⟨ψ| D(√2 α) (-1)^{a†a} |χ⟩|²`* (`wigner_beamSplitterState`). By
definition `W_σ(α) = (2/π) ∑ ψ_j χ_k (ψ_{j'} χ_{k'})^* ⟨j', k'| U† (Π(α) ⊗ 1) U |j, k⟩` with
`Π(α) = D(2α) (-1)^{a†a}`. The kernel `bsKernel` satisfies, in `j` and in `k`, the recursions that
come from `U a† U† = (a† - b†)/√2`, `U b† U† = (a† + b†)/√2`, `U† (a ± b) U = √2 b, √2 a` and
`Π(α) a† = (2α^* - a†) Π(α)` (`bsKernel_succ_left`, `bsKernel_succ_right`). The product
`⟨j'| D(√2α) Π |k⟩ ⟨j| D(√2α) Π |k'⟩^*` satisfies the same recursions (`crossTerm_succ_left`,
`crossTerm_succ_right`) and has the same values at `j = k = 0` (`bsKernel_zero_zero`), so the two
are equal (`bsKernel_eq`). This is the source's "absolute square of a cross Wigner function".
-/

open scoped ComplexOrder Nat
open Polynomial

@[expose] public noncomputable section

namespace F17

/-! ### Generalities -/

lemma star_beamSplitter (j k m n : ℕ) : star (beamSplitter j k m n) = beamSplitter j k m n := by
  unfold beamSplitter
  split_ifs
  · exact Complex.conj_ofReal _
  · exact star_zero _

lemma beamSplitter_tail {j k n : ℕ} (h : j + k < n) : beamSplitter j k (j + k - n) n = 0 :=
  beamSplitter_eq_zero (by omega)

lemma summable_of_eventually_zero {f : ℕ → ℂ} (B : ℕ) (h : ∀ n, B < n → f n = 0) :
    Summable f :=
  summable_of_ne_finset_zero (s := Finset.range (B + 1)) fun n hn =>
    h n (by simp only [Finset.mem_range, not_lt] at hn; omega)

lemma sqrt_two_ne_zero : ((√2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'

lemma sum3_comm {ι : Type*} (S : Finset ℕ) (I : Finset ι) (f : ℕ → ℕ → ℕ → ι → ℂ) :
    ∑ m ∈ S, ∑ m' ∈ S, ∑ n ∈ S, ∑ p ∈ I, f m m' n p =
      ∑ p ∈ I, ∑ m ∈ S, ∑ m' ∈ S, ∑ n ∈ S, f m m' n p := by
  calc _ = ∑ m ∈ S, ∑ m' ∈ S, ∑ p ∈ I, ∑ n ∈ S, f m m' n p :=
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => Finset.sum_comm
    _ = ∑ m ∈ S, ∑ p ∈ I, ∑ m' ∈ S, ∑ n ∈ S, f m m' n p :=
        Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

lemma sum2_comm {ι : Type*} (S : Finset ℕ) (I : Finset ι) (f : ℕ → ℕ → ι → ℂ) :
    ∑ m ∈ S, ∑ n ∈ S, ∑ p ∈ I, f m n p = ∑ p ∈ I, ∑ m ∈ S, ∑ n ∈ S, f m n p := by
  calc _ = ∑ m ∈ S, ∑ p ∈ I, ∑ n ∈ S, f m n p :=
        Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-! ### The output of the beam splitter -/

/-- A bound for the photon numbers of the output. -/
def outBound (ψ χ : ℕ →₀ ℂ) : ℕ := ψ.support.sup id + χ.support.sup id

lemma le_outBound {ψ χ : ℕ →₀ ℂ} {j k : ℕ} (hj : j ∈ ψ.support) (hk : k ∈ χ.support) :
    j + k ≤ outBound ψ χ :=
  Nat.add_le_add (Finset.le_sup (f := id) hj) (Finset.le_sup (f := id) hk)

lemma outputAmplitude_eq_prod (ψ χ : ℕ →₀ ℂ) (m n : ℕ) :
    outputAmplitude ψ χ m n = ∑ p ∈ ψ.support ×ˢ χ.support,
      ψ p.1 * χ p.2 * beamSplitter p.1 p.2 m n := by
  rw [Finset.sum_product]
  rfl

lemma outputAmplitude_eq_zero (ψ χ : ℕ →₀ ℂ) {m n : ℕ} (h : outBound ψ χ < m + n) :
    outputAmplitude ψ χ m n = 0 := by
  rw [outputAmplitude_eq_prod]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_product] at hp
  have := le_outBound hp.1 hp.2
  rw [beamSplitter_eq_zero (by omega), mul_zero]

lemma beamSplitterState_eq_sum (ψ χ : ℕ →₀ ℂ) (m m' : ℕ) :
    beamSplitterState ψ χ m m' = ∑ n ∈ Finset.range (outBound ψ χ + 1),
      outputAmplitude ψ χ m n * star (outputAmplitude ψ χ m' n) :=
  tsum_eq_sum fun n hn => by
    rw [outputAmplitude_eq_zero ψ χ (by simp only [Finset.mem_range, not_lt] at hn; omega),
      zero_mul]

lemma beamSplitterState_left (ψ χ : ℕ →₀ ℂ) {m : ℕ} (hm : m ∉ Finset.range (outBound ψ χ + 1))
    (m' : ℕ) : beamSplitterState ψ χ m m' = 0 := by
  rw [beamSplitterState_eq_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [outputAmplitude_eq_zero ψ χ (by simp only [Finset.mem_range, not_lt] at hm; omega),
    zero_mul]

lemma beamSplitterState_right (ψ χ : ℕ →₀ ℂ) (m : ℕ) {m' : ℕ}
    (hm : m' ∉ Finset.range (outBound ψ χ + 1)) : beamSplitterState ψ χ m m' = 0 := by
  rw [beamSplitterState_eq_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [outputAmplitude_eq_zero ψ χ (m := m') (n := n)
    (by simp only [Finset.mem_range, not_lt] at hm; omega), star_zero, mul_zero]

/-- **The beam splitter is orthogonal**, as a matrix on pairs of photon numbers. -/
theorem beamSplitter_orth_full {B j k j' k' : ℕ} (h : j + k ≤ B) (h' : j' + k' ≤ B) :
    ∑ m ∈ Finset.range (B + 1), ∑ n ∈ Finset.range (B + 1),
      beamSplitter j k m n * beamSplitter j' k' m n = if j = j' ∧ k = k' then 1 else 0 := by
  obtain ⟨N, hN⟩ : ∃ N, j + k = N := ⟨_, rfl⟩
  obtain rfl : k = N - j := by omega
  have step : ∀ m ∈ Finset.range (B + 1), ∑ n ∈ Finset.range (B + 1),
      beamSplitter j (N - j) m n * beamSplitter j' k' m n =
        beamSplitter j (N - j) m (N - m) * beamSplitter j' k' m (N - m) := fun m _ => by
    refine Finset.sum_eq_single (N - m) (fun n _ hn => ?_) (fun hn => ?_)
    · rw [beamSplitter_eq_zero (by omega), zero_mul]
    · exact absurd (Finset.mem_range.2 (by omega)) hn
  have hsub : ∀ m ∈ Finset.range (B + 1), m ∉ Finset.range (N + 1) →
      beamSplitter j (N - j) m (N - m) * beamSplitter j' k' m (N - m) = 0 := fun m _ hm => by
    simp only [Finset.mem_range, not_lt] at hm
    rw [beamSplitter_eq_zero (by omega), zero_mul]
  rw [Finset.sum_congr rfl step,
    ← Finset.sum_subset (Finset.range_mono (by omega : N + 1 ≤ B + 1)) hsub]
  by_cases hN' : j' + k' = N
  · obtain rfl : k' = N - j' := by omega
    rw [beamSplitter_orth N (by omega) (by omega)]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [Finset.sum_eq_zero fun m hm => ?_, ite_eq_right (by omega)]
    simp only [Finset.mem_range] at hm
    rw [beamSplitter_eq_zero (j := j') (by omega), mul_zero]

/-- **Beam-splitter states are states.** -/
theorem isState_beamSplitterState {ψ χ : ℕ →₀ ℂ} (hψ : IsFockBoundedPure ψ)
    (hχ : IsFockBoundedPure χ) : IsState (beamSplitterState ψ χ) := by
  set R := Finset.range (outBound ψ χ + 1)
  set I := ψ.support ×ˢ χ.support
  refine ⟨fun v => ?_, ?_⟩
  · -- the quadratic form is a sum of squares
    have e : ∑ m ∈ v.support, ∑ m' ∈ v.support, star (v m) * beamSplitterState ψ χ m m' * v m' =
        ∑ n ∈ R, (∑ m ∈ v.support, star (v m) * outputAmplitude ψ χ m n) *
          star (∑ m ∈ v.support, star (v m) * outputAmplitude ψ χ m n) := by
      have hR : ∀ n, (∑ m ∈ v.support, star (v m) * outputAmplitude ψ χ m n) *
          star (∑ m ∈ v.support, star (v m) * outputAmplitude ψ χ m n) =
          ∑ m ∈ v.support, ∑ m' ∈ v.support, star (v m) *
            (outputAmplitude ψ χ m n * star (outputAmplitude ψ χ m' n)) * v m' := fun n => by
        rw [star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
        rw [star_mul', star_star]
        ring
      rw [Finset.sum_congr rfl fun n _ => hR n]
      simp only [beamSplitterState_eq_sum, Finset.mul_sum, Finset.sum_mul]
      exact sum2_comm _ _ _
    rw [e]
    refine Finset.sum_nonneg fun n _ => ?_
    rw [Complex.star_def, Complex.mul_conj]
    exact Complex.zero_le_real.2 (Complex.normSq_nonneg _)
  · -- the trace is one
    have hz : ∀ m ∉ R, beamSplitterState ψ χ m m = 0 := fun m hm =>
      beamSplitterState_left ψ χ hm m
    suffices hs : ∑ m ∈ R, beamSplitterState ψ χ m m = 1 by
      rw [← hs]
      exact hasSum_sum_of_ne_finset_zero hz
    have hexp : ∀ m n, outputAmplitude ψ χ m n * star (outputAmplitude ψ χ m n) =
        ∑ p ∈ I, ∑ p' ∈ I, ψ p.1 * χ p.2 * star (ψ p'.1 * χ p'.2) *
          (beamSplitter p.1 p.2 m n * beamSplitter p'.1 p'.2 m n) := fun m n => by
      rw [outputAmplitude_eq_prod, star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
      rw [star_mul', star_mul', star_beamSplitter]
      ring
    have horth : ∀ p ∈ I, ∀ p' ∈ I, ∑ m ∈ R, ∑ n ∈ R,
        beamSplitter p.1 p.2 m n * beamSplitter p'.1 p'.2 m n = if p = p' then 1 else 0 :=
      fun p hp p' hp' => by
        rw [Finset.mem_product] at hp hp'
        rw [beamSplitter_orth_full (le_outBound hp.1 hp.2) (le_outBound hp'.1 hp'.2)]
        by_cases hpp : p = p'
        · subst hpp
          simp
        · rw [ite_eq_right (fun h => hpp (Prod.ext h.1 h.2)), ite_eq_right hpp]
    have hnorm : ∀ f0 : ℕ →₀ ℂ, IsFockBoundedPure f0 →
        ∑ j ∈ f0.support, f0 j * star (f0 j) = 1 := fun f0 hf0 => by
      have h := congrArg (fun x : ℝ => (x : ℂ)) hf0
      push_cast at h
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => by rw [Complex.star_def, Complex.mul_conj']
    calc ∑ m ∈ R, beamSplitterState ψ χ m m
        = ∑ m ∈ R, ∑ n ∈ R, ∑ p ∈ I, ∑ p' ∈ I, ψ p.1 * χ p.2 * star (ψ p'.1 * χ p'.2) *
            (beamSplitter p.1 p.2 m n * beamSplitter p'.1 p'.2 m n) :=
          Finset.sum_congr rfl fun m _ => by
            rw [beamSplitterState_eq_sum]
            exact Finset.sum_congr rfl fun n _ => hexp m n
      _ = ∑ p ∈ I, ∑ p' ∈ I, ψ p.1 * χ p.2 * star (ψ p'.1 * χ p'.2) *
            ∑ m ∈ R, ∑ n ∈ R, beamSplitter p.1 p.2 m n * beamSplitter p'.1 p'.2 m n := by
          rw [sum2_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [sum2_comm]
          refine Finset.sum_congr rfl fun p' _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ p ∈ I, ψ p.1 * χ p.2 * star (ψ p.1 * χ p.2) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.sum_congr rfl fun p' hp' => by rw [horth p hp p' hp']]
          simp only [mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq, ite_eq_left hp]
      _ = (∑ j ∈ ψ.support, ψ j * star (ψ j)) * ∑ k ∈ χ.support, χ k * star (χ k) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [star_mul']
          ring
      _ = 1 := by rw [hnorm ψ hψ, hnorm χ hχ, one_mul]

/-! ### The kernel `⟨j', k'| U† (Π(α) ⊗ 1) U |j, k⟩` -/

/-- The displaced parity `⟨m'| Π(α) |m⟩ = ⟨m'| D(2α) |m⟩ (-1)^m`. -/
def parityKernel (α : ℂ) (m' m : ℕ) : ℂ := displacement (2 * α) m' m * (-1) ^ m

lemma parityKernel_succ (α : ℂ) (m' m : ℕ) :
    ((√((m : ℝ) + 1) : ℝ) : ℂ) * parityKernel α m' (m + 1) =
      -(((√(m' : ℝ) : ℝ) : ℂ) * parityKernel α (m' - 1) m) +
        star (2 * α) * parityKernel α m' m := by
  unfold parityKernel
  rw [pow_succ]
  linear_combination (-(-1 : ℂ) ^ m) * displacement_creation (2 * α) m' m

/-- The kernel `⟨j', k'| U† (Π(α) ⊗ 1) U |j, k⟩`. The beam splitter keeps the total photon
number, so only the outputs `|j + k - n, n⟩` and `|j' + k' - n, n⟩` contribute. -/
def bsKernel (α : ℂ) (j k j' k' : ℕ) : ℂ :=
  ∑' n, beamSplitter j' k' (j' + k' - n) n * parityKernel α (j' + k' - n) (j + k - n) *
    beamSplitter j k (j + k - n) n

lemma summable_bsKernel (α : ℂ) (j k j' k' : ℕ) :
    Summable fun n => beamSplitter j' k' (j' + k' - n) n *
      parityKernel α (j' + k' - n) (j + k - n) * beamSplitter j k (j + k - n) n :=
  summable_of_eventually_zero (j + k) fun n hn => by rw [beamSplitter_tail hn, mul_zero]

lemma bracket_plus (j' k' n : ℕ) :
    ((√((j' + k' - n : ℕ) : ℝ) : ℝ) : ℂ) * beamSplitter j' k' (j' + k' - n) n +
      ((√((n : ℝ) + 1) : ℝ) : ℂ) * beamSplitter j' k' (j' + k' - n - 1) (n + 1) =
    ((√2 : ℝ) : ℂ) * (((√(k' : ℝ) : ℝ) : ℂ) * beamSplitter j' (k' - 1) (j' + k' - n - 1) n) := by
  by_cases hn : n < j' + k'
  · have h := beamSplitter_annihilation_plus j' k' (j' + k' - n - 1) n
    have e : ((j' + k' - n - 1 : ℕ) : ℝ) + 1 = ((j' + k' - n : ℕ) : ℝ) := by
      rw [← Nat.cast_succ]
      congr 1
      omega
    rw [show j' + k' - n - 1 + 1 = j' + k' - n by omega, e] at h
    exact h
  · rw [show j' + k' - n = 0 by omega,
      beamSplitter_eq_zero (j := j') (k := k') (m := 0 - 1) (n := n + 1) (by omega)]
    rcases k' with - | k'
    · simp
    · rw [beamSplitter_eq_zero (j := j') (k := k' + 1 - 1) (m := 0 - 1) (n := n) (by omega)]
      simp

lemma bracket_minus (j' k' n : ℕ) :
    ((√((j' + k' - n : ℕ) : ℝ) : ℝ) : ℂ) * beamSplitter j' k' (j' + k' - n) n -
      ((√((n : ℝ) + 1) : ℝ) : ℂ) * beamSplitter j' k' (j' + k' - n - 1) (n + 1) =
    ((√2 : ℝ) : ℂ) * (((√(j' : ℝ) : ℝ) : ℂ) * beamSplitter (j' - 1) k' (j' + k' - n - 1) n) := by
  by_cases hn : n < j' + k'
  · have h := beamSplitter_annihilation_minus j' k' (j' + k' - n - 1) n
    have e : ((j' + k' - n - 1 : ℕ) : ℝ) + 1 = ((j' + k' - n : ℕ) : ℝ) := by
      rw [← Nat.cast_succ]
      congr 1
      omega
    rw [show j' + k' - n - 1 + 1 = j' + k' - n by omega, e] at h
    exact h
  · rw [show j' + k' - n = 0 by omega,
      beamSplitter_eq_zero (j := j') (k := k') (m := 0 - 1) (n := n + 1) (by omega)]
    rcases j' with - | j'
    · simp
    · rw [beamSplitter_eq_zero (j := j' + 1 - 1) (k := k') (m := 0 - 1) (n := n) (by omega)]
      simp

/-- The recursion of the kernel in `j`, from `U a† U† = (a† - b†)/√2`. -/
lemma bsKernel_succ_left (α : ℂ) (j k j' k' : ℕ) :
    ((√2 : ℝ) : ℂ) * (((√((j : ℝ) + 1) : ℝ) : ℂ) * bsKernel α (j + 1) k j' k') =
      star (2 * α) * bsKernel α j k j' k' -
        ((√2 : ℝ) : ℂ) * (((√(k' : ℝ) : ℝ) : ℂ) * bsKernel α j k j' (k' - 1)) := by
  have hs : ∀ f : ℕ → ℂ, (∀ n, j + k + 1 < n → f n = 0) → Summable f :=
    fun f hf => summable_of_eventually_zero _ hf
  let T1 : ℕ → ℂ := fun n => beamSplitter j' k' (j' + k' - n) n *
    parityKernel α (j' + k' - n) (j + 1 + k - n) *
    (((√((j + 1 + k - n : ℕ) : ℝ) : ℝ) : ℂ) * beamSplitter j k (j + k - n) n)
  let T2 : ℕ → ℂ := fun n => beamSplitter j' k' (j' + k' - n) n *
    parityKernel α (j' + k' - n) (j + 1 + k - n) *
    (((√(n : ℝ) : ℝ) : ℂ) * beamSplitter j k (j + 1 + k - n) (n - 1))
  let X : ℕ → ℂ := fun n => ((√((j' + k' - n : ℕ) : ℝ) : ℝ) : ℂ) *
    beamSplitter j' k' (j' + k' - n) n * parityKernel α (j' + k' - n - 1) (j + k - n) *
    beamSplitter j k (j + k - n) n
  let Y : ℕ → ℂ := fun n => ((√((n : ℝ) + 1) : ℝ) : ℂ) *
    beamSplitter j' k' (j' + k' - n - 1) (n + 1) *
    parityKernel α (j' + k' - n - 1) (j + k - n) * beamSplitter j k (j + k - n) n
  have c1 : ∀ n, T1 n - T2 n = ((√2 : ℝ) : ℂ) * (((√((j : ℝ) + 1) : ℝ) : ℂ) *
      (beamSplitter j' k' (j' + k' - n) n * parityKernel α (j' + k' - n) (j + 1 + k - n) *
        beamSplitter (j + 1) k (j + 1 + k - n) n)) := fun n => by
    have h := beamSplitter_creation_left j k (j + 1 + k - n) n
    rw [show j + 1 + k - n - 1 = j + k - n by omega] at h
    have h' : ((√2 : ℝ) : ℂ) * (((√((j : ℝ) + 1) : ℝ) : ℂ) *
        beamSplitter (j + 1) k (j + 1 + k - n) n) =
        ((√((j + 1 + k - n : ℕ) : ℝ) : ℝ) : ℂ) * beamSplitter j k (j + k - n) n -
          ((√(n : ℝ) : ℝ) : ℂ) * beamSplitter j k (j + 1 + k - n) (n - 1) := by
      rw [h]
      field_simp [sqrt_two_ne_zero]
    simp only [T1, T2]
    linear_combination (-(beamSplitter j' k' (j' + k' - n) n *
      parityKernel α (j' + k' - n) (j + 1 + k - n))) * h'
  have c2 : ∀ n, T1 n = star (2 * α) * (beamSplitter j' k' (j' + k' - n) n *
      parityKernel α (j' + k' - n) (j + k - n) * beamSplitter j k (j + k - n) n) - X n :=
    fun n => by
    simp only [T1, X]
    by_cases hn : n ≤ j + k
    · have hp := parityKernel_succ α (j' + k' - n) (j + k - n)
      rw [show j + k - n + 1 = j + 1 + k - n by omega] at hp
      have e : ((j + 1 + k - n : ℕ) : ℝ) = ((j + k - n : ℕ) : ℝ) + 1 := by
        rw [← Nat.cast_succ]
        congr 1
        omega
      rw [e]
      linear_combination (beamSplitter j' k' (j' + k' - n) n *
        beamSplitter j k (j + k - n) n) * hp
    · rw [beamSplitter_eq_zero (j := j) (k := k) (m := j + k - n) (n := n) (by omega)]
      ring
  have hT2 : Summable T2 := hs _ fun n hn => by
    simp only [T2]
    rw [beamSplitter_eq_zero (j := j) (k := k) (m := j + 1 + k - n) (n := n - 1) (by omega)]
    ring
  have hX : Summable X := hs _ fun n hn => by
    simp only [X]
    rw [beamSplitter_tail (by omega : j + k < n), mul_zero]
  have hY : Summable Y := hs _ fun n hn => by
    simp only [Y]
    rw [beamSplitter_tail (by omega : j + k < n), mul_zero]
  have c3 : ∑' n, T2 n = ∑' n, Y n := by
    rw [hT2.tsum_eq_zero_add]
    have h0 : T2 0 = 0 := by simp [T2]
    rw [h0, zero_add]
    refine tsum_congr fun n => ?_
    simp only [T2, Y]
    rw [show j + 1 + k - (n + 1) = j + k - n by omega, show n + 1 - 1 = n by omega,
      show j' + k' - (n + 1) = j' + k' - n - 1 by omega]
    push_cast
    ring
  have c4 : ∀ n, X n + Y n = ((√2 : ℝ) : ℂ) * (((√(k' : ℝ) : ℝ) : ℂ) *
      (beamSplitter j' (k' - 1) (j' + (k' - 1) - n) n *
        parityKernel α (j' + (k' - 1) - n) (j + k - n) * beamSplitter j k (j + k - n) n)) :=
    fun n => by
    have hb := bracket_plus j' k' n
    simp only [X, Y]
    rcases k' with - | k'
    · simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, mul_zero] at hb ⊢
      linear_combination (parityKernel α (j' + 0 - n - 1) (j + k - n) *
        beamSplitter j k (j + k - n) n) * hb
    · rw [show j' + (k' + 1 - 1) - n = j' + (k' + 1) - n - 1 by omega]
      linear_combination (parityKernel α (j' + (k' + 1) - n - 1) (j + k - n) *
        beamSplitter j k (j + k - n) n) * hb
  have e1 : HasSum (fun n => T1 n - T2 n)
      (star (2 * α) * bsKernel α j k j' k' - ∑' n, X n - ∑' n, Y n) := by
    refine HasSum.sub ?_ ?_
    · exact (((summable_bsKernel α j k j' k').hasSum.mul_left (star (2 * α))).sub
        hX.hasSum).congr_fun c2
    · rw [← c3]
      exact hT2.hasSum
  have e2 : ∑' n, X n + ∑' n, Y n =
      ((√2 : ℝ) : ℂ) * (((√(k' : ℝ) : ℝ) : ℂ) * bsKernel α j k j' (k' - 1)) := by
    rw [← hX.tsum_add hY, tsum_congr c4, tsum_mul_left, tsum_mul_left]
    rfl
  have e3 : HasSum (fun n => T1 n - T2 n)
      (((√2 : ℝ) : ℂ) * (((√((j : ℝ) + 1) : ℝ) : ℂ) * bsKernel α (j + 1) k j' k')) :=
    (((summable_bsKernel α (j + 1) k j' k').hasSum.mul_left _).mul_left _).congr_fun c1
  rw [e3.unique e1, sub_sub, e2]

/-- The recursion of the kernel in `k`, from `U b† U† = (a† + b†)/√2`. -/
lemma bsKernel_succ_right (α : ℂ) (j k j' k' : ℕ) :
    ((√2 : ℝ) : ℂ) * (((√((k : ℝ) + 1) : ℝ) : ℂ) * bsKernel α j (k + 1) j' k') =
      star (2 * α) * bsKernel α j k j' k' -
        ((√2 : ℝ) : ℂ) * (((√(j' : ℝ) : ℝ) : ℂ) * bsKernel α j k (j' - 1) k') := by
  have hs : ∀ f : ℕ → ℂ, (∀ n, j + k + 1 < n → f n = 0) → Summable f :=
    fun f hf => summable_of_eventually_zero _ hf
  let T1 : ℕ → ℂ := fun n => beamSplitter j' k' (j' + k' - n) n *
    parityKernel α (j' + k' - n) (j + (k + 1) - n) *
    (((√((j + (k + 1) - n : ℕ) : ℝ) : ℝ) : ℂ) * beamSplitter j k (j + k - n) n)
  let T2 : ℕ → ℂ := fun n => beamSplitter j' k' (j' + k' - n) n *
    parityKernel α (j' + k' - n) (j + (k + 1) - n) *
    (((√(n : ℝ) : ℝ) : ℂ) * beamSplitter j k (j + (k + 1) - n) (n - 1))
  let X : ℕ → ℂ := fun n => ((√((j' + k' - n : ℕ) : ℝ) : ℝ) : ℂ) *
    beamSplitter j' k' (j' + k' - n) n * parityKernel α (j' + k' - n - 1) (j + k - n) *
    beamSplitter j k (j + k - n) n
  let Y : ℕ → ℂ := fun n => ((√((n : ℝ) + 1) : ℝ) : ℂ) *
    beamSplitter j' k' (j' + k' - n - 1) (n + 1) *
    parityKernel α (j' + k' - n - 1) (j + k - n) * beamSplitter j k (j + k - n) n
  have c1 : ∀ n, T1 n + T2 n = ((√2 : ℝ) : ℂ) * (((√((k : ℝ) + 1) : ℝ) : ℂ) *
      (beamSplitter j' k' (j' + k' - n) n * parityKernel α (j' + k' - n) (j + (k + 1) - n) *
        beamSplitter j (k + 1) (j + (k + 1) - n) n)) := fun n => by
    have h := beamSplitter_creation_right j k (j + (k + 1) - n) n
    rw [show j + (k + 1) - n - 1 = j + k - n by omega] at h
    have h' : ((√2 : ℝ) : ℂ) * (((√((k : ℝ) + 1) : ℝ) : ℂ) *
        beamSplitter j (k + 1) (j + (k + 1) - n) n) =
        ((√((j + (k + 1) - n : ℕ) : ℝ) : ℝ) : ℂ) * beamSplitter j k (j + k - n) n +
          ((√(n : ℝ) : ℝ) : ℂ) * beamSplitter j k (j + (k + 1) - n) (n - 1) := by
      rw [h]
      field_simp [sqrt_two_ne_zero]
    simp only [T1, T2]
    linear_combination (-(beamSplitter j' k' (j' + k' - n) n *
      parityKernel α (j' + k' - n) (j + (k + 1) - n))) * h'
  have c2 : ∀ n, T1 n = star (2 * α) * (beamSplitter j' k' (j' + k' - n) n *
      parityKernel α (j' + k' - n) (j + k - n) * beamSplitter j k (j + k - n) n) - X n :=
    fun n => by
    simp only [T1, X]
    by_cases hn : n ≤ j + k
    · have hp := parityKernel_succ α (j' + k' - n) (j + k - n)
      rw [show j + k - n + 1 = j + (k + 1) - n by omega] at hp
      have e : ((j + (k + 1) - n : ℕ) : ℝ) = ((j + k - n : ℕ) : ℝ) + 1 := by
        rw [← Nat.cast_succ]
        congr 1
        omega
      rw [e]
      linear_combination (beamSplitter j' k' (j' + k' - n) n *
        beamSplitter j k (j + k - n) n) * hp
    · rw [beamSplitter_eq_zero (j := j) (k := k) (m := j + k - n) (n := n) (by omega)]
      ring
  have hT2 : Summable T2 := hs _ fun n hn => by
    simp only [T2]
    rw [beamSplitter_eq_zero (j := j) (k := k) (m := j + (k + 1) - n) (n := n - 1) (by omega)]
    ring
  have hX : Summable X := hs _ fun n hn => by
    simp only [X]
    rw [beamSplitter_tail (by omega : j + k < n), mul_zero]
  have hY : Summable Y := hs _ fun n hn => by
    simp only [Y]
    rw [beamSplitter_tail (by omega : j + k < n), mul_zero]
  have c3 : ∑' n, T2 n = ∑' n, Y n := by
    rw [hT2.tsum_eq_zero_add]
    have h0 : T2 0 = 0 := by simp [T2]
    rw [h0, zero_add]
    refine tsum_congr fun n => ?_
    simp only [T2, Y]
    rw [show j + (k + 1) - (n + 1) = j + k - n by omega, show n + 1 - 1 = n by omega,
      show j' + k' - (n + 1) = j' + k' - n - 1 by omega]
    push_cast
    ring
  have c4 : ∀ n, X n - Y n = ((√2 : ℝ) : ℂ) * (((√(j' : ℝ) : ℝ) : ℂ) *
      (beamSplitter (j' - 1) k' (j' - 1 + k' - n) n *
        parityKernel α (j' - 1 + k' - n) (j + k - n) * beamSplitter j k (j + k - n) n)) :=
    fun n => by
    have hb := bracket_minus j' k' n
    simp only [X, Y]
    rcases j' with - | j'
    · simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, mul_zero] at hb ⊢
      linear_combination (parityKernel α (0 + k' - n - 1) (j + k - n) *
        beamSplitter j k (j + k - n) n) * hb
    · rw [show j' + 1 - 1 + k' - n = j' + 1 + k' - n - 1 by omega]
      linear_combination (parityKernel α (j' + 1 + k' - n - 1) (j + k - n) *
        beamSplitter j k (j + k - n) n) * hb
  have e1 : HasSum (fun n => T1 n + T2 n)
      (star (2 * α) * bsKernel α j k j' k' - ∑' n, X n + ∑' n, Y n) := by
    refine HasSum.add ?_ ?_
    · exact (((summable_bsKernel α j k j' k').hasSum.mul_left (star (2 * α))).sub
        hX.hasSum).congr_fun c2
    · rw [← c3]
      exact hT2.hasSum
  have e2 : ∑' n, X n - ∑' n, Y n =
      ((√2 : ℝ) : ℂ) * (((√(j' : ℝ) : ℝ) : ℂ) * bsKernel α j k (j' - 1) k') := by
    rw [← hX.tsum_sub hY, tsum_congr c4, tsum_mul_left, tsum_mul_left]
    rfl
  have e3 : HasSum (fun n => T1 n + T2 n)
      (((√2 : ℝ) : ℂ) * (((√((k : ℝ) + 1) : ℝ) : ℂ) * bsKernel α j (k + 1) j' k')) :=
    (((summable_bsKernel α j (k + 1) j' k').hasSum.mul_left _).mul_left _).congr_fun c1
  rw [e3.unique e1, ← e2]
  ring

/-! ### The product of two cross amplitudes satisfies the same recursions -/

/-- `⟨j| D(√2 α) (-1)^{a†a} |k⟩`. -/
def crossKernel (α : ℂ) (j k : ℕ) : ℂ := displacement ((√2 : ℝ) * α) j k * (-1) ^ k

/-- `⟨j'| D(√2 α) Π |k⟩ ⟨j| D(√2 α) Π |k'⟩^*`. -/
def crossTerm (α : ℂ) (j k j' k' : ℕ) : ℂ := crossKernel α j' k * star (crossKernel α j k')

lemma sqrt_two_mul_star (α : ℂ) :
    ((√2 : ℝ) : ℂ) * star (((√2 : ℝ) : ℂ) * α) = star (2 * α) := by
  have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  rw [star_mul', star_mul', Complex.star_def, Complex.conj_ofReal, ← mul_assoc, h2, map_ofNat]

lemma crossKernel_succ (α : ℂ) (j k : ℕ) :
    ((√((k : ℝ) + 1) : ℝ) : ℂ) * crossKernel α j (k + 1) =
      -(((√(j : ℝ) : ℝ) : ℂ) * crossKernel α (j - 1) k) +
        star (((√2 : ℝ) : ℂ) * α) * crossKernel α j k := by
  unfold crossKernel
  rw [pow_succ]
  linear_combination (-(-1 : ℂ) ^ k) * displacement_creation (((√2 : ℝ) : ℂ) * α) j k

lemma star_crossKernel_succ (α : ℂ) (j k : ℕ) :
    ((√((j : ℝ) + 1) : ℝ) : ℂ) * star (crossKernel α (j + 1) k) =
      -(((√(k : ℝ) : ℝ) : ℂ) * star (crossKernel α j (k - 1))) +
        star (((√2 : ℝ) : ℂ) * α) * star (crossKernel α j k) := by
  have h := congrArg star (displacement_annihilation (((√2 : ℝ) : ℂ) * α) j k)
  simp only [star_mul', star_add, Complex.star_def, Complex.conj_ofReal] at h
  unfold crossKernel
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, map_pow, map_neg, map_one]
  rcases k with - | k
  · simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul, pow_zero,
      mul_one, neg_zero, zero_add] at h ⊢
    linear_combination h
  · simp only [Nat.add_sub_cancel] at h ⊢
    rw [pow_succ]
    linear_combination (-(-1 : ℂ) ^ k) * h

lemma crossTerm_succ_left (α : ℂ) (j k j' k' : ℕ) :
    ((√2 : ℝ) : ℂ) * (((√((j : ℝ) + 1) : ℝ) : ℂ) * crossTerm α (j + 1) k j' k') =
      star (2 * α) * crossTerm α j k j' k' -
        ((√2 : ℝ) : ℂ) * (((√(k' : ℝ) : ℝ) : ℂ) * crossTerm α j k j' (k' - 1)) := by
  unfold crossTerm
  rw [← sqrt_two_mul_star]
  linear_combination ((√2 : ℝ) : ℂ) * crossKernel α j' k * star_crossKernel_succ α j k'

lemma crossTerm_succ_right (α : ℂ) (j k j' k' : ℕ) :
    ((√2 : ℝ) : ℂ) * (((√((k : ℝ) + 1) : ℝ) : ℂ) * crossTerm α j (k + 1) j' k') =
      star (2 * α) * crossTerm α j k j' k' -
        ((√2 : ℝ) : ℂ) * (((√(j' : ℝ) : ℝ) : ℂ) * crossTerm α j k (j' - 1) k') := by
  unfold crossTerm
  rw [← sqrt_two_mul_star]
  linear_combination ((√2 : ℝ) : ℂ) * star (crossKernel α j k') * crossKernel_succ α j' k

/-! ### The values at `j = k = 0` -/

lemma splitCoeff_top (j k : ℕ) : splitCoeff j k (j + k) = 1 := by
  have h1 : (X - 1 : ℝ[X]).Monic := by simpa using monic_X_sub_C (1 : ℝ)
  have h2 : (X + 1 : ℝ[X]).Monic := by simpa using monic_X_add_C (1 : ℝ)
  have hd1 : (X - 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℝ)
  have hd2 : (X + 1 : ℝ[X]).natDegree = 1 := by simp
  have hd : ((X - 1 : ℝ[X]) ^ j * (X + 1) ^ k).natDegree = j + k := by
    rw [(h1.pow j).natDegree_mul (h2.pow k), h1.natDegree_pow, h2.natDegree_pow, hd1, hd2,
      mul_one, mul_one]
  unfold splitCoeff
  rw [← hd]
  exact ((h1.pow j).mul (h2.pow k)).coeff_natDegree

lemma displacement_col_zero (β : ℂ) (m : ℕ) :
    displacement β m 0 = Real.exp (-‖β‖ ^ 2 / 2) * (β ^ m / ((√(m ! : ℝ) : ℝ) : ℂ)) := by
  have hs : ((√(m ! : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast m.factorial_pos
  have hsq : ((m ! : ℕ) : ℂ) = ((√(m ! : ℝ) : ℝ) : ℂ) * ((√(m ! : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast
    rfl
  simp only [displacement, Nat.min_zero, zero_add, Finset.sum_range_one, Nat.factorial_zero,
    Nat.cast_one, mul_one, Nat.sub_zero, pow_zero, one_mul]
  rw [hsq]
  field_simp

/-- The kernel at `j = k = 0`: both sides are `e^{-2|α|²} (√2 α)^{j'+k'} / √(j'! k'!)`. -/
lemma bsKernel_zero_zero (α : ℂ) (j' k' : ℕ) :
    bsKernel α 0 0 j' k' = crossTerm α 0 0 j' k' := by
  have hb : bsKernel α 0 0 j' k' =
      beamSplitter j' k' (j' + k') 0 * parityKernel α (j' + k') 0 := by
    unfold bsKernel
    rw [tsum_eq_single 0 fun n hn => by
      rw [beamSplitter_vacuum, ite_eq_right (by omega), mul_zero]]
    simp [beamSplitter_vacuum]
  have ht : crossTerm α 0 0 j' k' = displacement ((√2 : ℝ) * α) j' 0 *
      displacement ((√2 : ℝ) * α) k' 0 := by
    unfold crossTerm crossKernel
    rw [star_mul', displacement_star, star_pow, star_neg, star_one]
    have hs : ((-1 : ℂ) ^ k') * (-1) ^ k' = 1 := by
      rw [← mul_pow]
      norm_num
    simp only [pow_zero, mul_one, add_zero]
    linear_combination (displacement ((√2 : ℝ) * α) j' 0 *
      displacement ((√2 : ℝ) * α) k' 0) * hs
  have hn2 : ‖2 * α‖ = 2 * ‖α‖ := by rw [norm_mul, Complex.norm_two]
  have hng : ‖((√2 : ℝ) : ℂ) * α‖ = √2 * ‖α‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have he : Real.exp (-‖2 * α‖ ^ 2 / 2) = Real.exp (-‖((√2 : ℝ) : ℂ) * α‖ ^ 2 / 2) *
      Real.exp (-‖((√2 : ℝ) : ℂ) * α‖ ^ 2 / 2) := by
    rw [← Real.exp_add, hn2, hng, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    congr 1
    ring
  have hss : splitScale j' k' (j' + k') 0 =
      √((j' + k')! : ℝ) / (√(j' ! : ℝ) * √(k' ! : ℝ)) / √2 ^ (j' + k') := by
    rw [splitScale, Nat.factorial_zero, Nat.cast_one, mul_one,
      Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
  have hpos : ∀ n : ℕ, ((√(n ! : ℝ) : ℝ) : ℂ) ≠ 0 := fun n => by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
    exact_mod_cast n.factorial_pos
  have h2N : (2 : ℂ) ^ (j' + k') = ((√2 : ℝ) : ℂ) ^ (j' + k') * ((√2 : ℝ) : ℂ) ^ (j' + k') := by
    rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  rw [hb, ht, parityKernel, pow_zero, mul_one,
    beamSplitter_eq (by omega : j' + k' + 0 = j' + k'), splitCoeff_top, mul_one,
    displacement_col_zero, displacement_col_zero, displacement_col_zero, he, hss,
    mul_pow (2 : ℂ) α, h2N, mul_pow ((√2 : ℝ) : ℂ) α j', mul_pow ((√2 : ℝ) : ℂ) α k']
  have := hpos (j' + k')
  have := hpos j'
  have := hpos k'
  have := sqrt_two_ne_zero
  push_cast
  field_simp
  ring

/-- **The kernel is a product of two cross amplitudes**:
`⟨j', k'| U† (Π(α) ⊗ 1) U |j, k⟩ = ⟨j'| D(√2α) Π |k⟩ ⟨j| D(√2α) Π |k'⟩^*`. -/
theorem bsKernel_eq (α : ℂ) : ∀ j k j' k', bsKernel α j k j' k' = crossTerm α j k j' k' := by
  have hs : ∀ m : ℕ, ((√((m : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := fun m => sqrt_succ_ne_zero m
  intro j
  induction j with
  | zero =>
    intro k
    induction k with
    | zero => exact bsKernel_zero_zero α
    | succ k ih =>
      intro j' k'
      have e1 := bsKernel_succ_right α 0 k j' k'
      rw [ih j' k', ih (j' - 1) k', ← crossTerm_succ_right] at e1
      exact mul_left_cancel₀ (hs k) (mul_left_cancel₀ sqrt_two_ne_zero e1)
  | succ j ih =>
    intro k j' k'
    have e1 := bsKernel_succ_left α j k j' k'
    rw [ih k j' k', ih k j' (k' - 1), ← crossTerm_succ_left] at e1
    exact mul_left_cancel₀ (hs j) (mul_left_cancel₀ sqrt_two_ne_zero e1)

/-! ### The Wigner function of a beam-splitter state -/

/-- The cross amplitude `⟨ψ| D(√2 α) (-1)^{a†a} |χ⟩`. -/
def crossAmp (ψ χ : ℕ →₀ ℂ) (α : ℂ) : ℂ :=
  ∑ j ∈ ψ.support, ∑ k ∈ χ.support, star (ψ j) * crossKernel α j k * χ k

lemma ltriple_eq (α : ℂ) {B j k j' k' : ℕ} (h : j + k ≤ B) (h' : j' + k' ≤ B) :
    ∑ m ∈ Finset.range (B + 1), ∑ m' ∈ Finset.range (B + 1), ∑ n ∈ Finset.range (B + 1),
      beamSplitter j' k' m' n * parityKernel α m' m * beamSplitter j k m n =
        bsKernel α j k j' k' := by
  set R := Finset.range (B + 1)
  have hc : ∑ m ∈ R, ∑ m' ∈ R, ∑ n ∈ R,
      beamSplitter j' k' m' n * parityKernel α m' m * beamSplitter j k m n =
      ∑ n ∈ R, ∑ m ∈ R, ∑ m' ∈ R,
        beamSplitter j' k' m' n * parityKernel α m' m * beamSplitter j k m n := by
    calc _ = ∑ m ∈ R, ∑ n ∈ R, ∑ m' ∈ R,
          beamSplitter j' k' m' n * parityKernel α m' m * beamSplitter j k m n :=
          Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hc, bsKernel, tsum_eq_sum (s := R) fun n hn => by
    rw [beamSplitter_tail (by simp only [R, Finset.mem_range, not_lt] at hn; omega), zero_mul,
      zero_mul]]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_eq_single (j + k - n) (fun m _ hm => ?_) (fun hm => ?_)]
  · rw [Finset.sum_eq_single (j' + k' - n) (fun m' _ hm' => ?_) (fun hm' => ?_)]
    · rw [beamSplitter_eq_zero (j := j') (k := k') (m := m') (n := n) (by omega), zero_mul,
        zero_mul]
    · exact absurd (Finset.mem_range.2 (by omega)) hm'
  · refine Finset.sum_eq_zero fun m' _ => ?_
    rw [beamSplitter_eq_zero (j := j) (k := k) (m := m) (n := n) (by omega), mul_zero]
  · exact absurd (Finset.mem_range.2 (by omega)) hm

/-- **The Wigner function of a beam-splitter state** is
`(2/π) |⟨ψ| D(√2 α) (-1)^{a†a} |χ⟩|²`. -/
theorem wigner_beamSplitterState (ψ χ : ℕ →₀ ℂ) (α : ℂ) :
    wigner (beamSplitterState ψ χ) α =
      2 / Real.pi * (crossAmp ψ χ α * star (crossAmp ψ χ α)) := by
  set R := Finset.range (outBound ψ χ + 1)
  set I := ψ.support ×ˢ χ.support
  rw [wigner_eq_sum _ R (fun m hm m' => beamSplitterState_left ψ χ hm m')
    (fun m m' hm' => beamSplitterState_right ψ χ m hm')]
  congr 1
  have hexp : ∀ m m', beamSplitterState ψ χ m m' * (displacement (2 * α) m' m * (-1) ^ m) =
      ∑ n ∈ R, ∑ p ∈ I, ∑ p' ∈ I, ψ p.1 * χ p.2 * star (ψ p'.1 * χ p'.2) *
        (beamSplitter p'.1 p'.2 m' n * parityKernel α m' m * beamSplitter p.1 p.2 m n) :=
    fun m m' => by
    rw [beamSplitterState_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [outputAmplitude_eq_prod, outputAmplitude_eq_prod, star_sum, Finset.sum_mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [star_mul', star_mul', star_beamSplitter, parityKernel]
    ring
  calc ∑ m ∈ R, ∑ m' ∈ R, beamSplitterState ψ χ m m' * (displacement (2 * α) m' m * (-1) ^ m)
      = ∑ m ∈ R, ∑ m' ∈ R, ∑ n ∈ R, ∑ p ∈ I, ∑ p' ∈ I,
          ψ p.1 * χ p.2 * star (ψ p'.1 * χ p'.2) *
            (beamSplitter p'.1 p'.2 m' n * parityKernel α m' m * beamSplitter p.1 p.2 m n) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => hexp m m'
    _ = ∑ p ∈ I, ∑ p' ∈ I, ψ p.1 * χ p.2 * star (ψ p'.1 * χ p'.2) *
          crossTerm α p.1 p.2 p'.1 p'.2 := by
        rw [sum3_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [sum3_comm]
        refine Finset.sum_congr rfl fun p' hp' => ?_
        rw [Finset.mem_product] at hp hp'
        rw [← bsKernel_eq, ← ltriple_eq α (le_outBound hp.1 hp.2) (le_outBound hp'.1 hp'.2),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ j ∈ ψ.support, ∑ k ∈ χ.support, ∑ j' ∈ ψ.support, ∑ k' ∈ χ.support,
          ψ j * χ k * star (ψ j' * χ k') * crossTerm α j k j' k' := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_product]
    _ = ∑ j ∈ ψ.support, ∑ j' ∈ ψ.support, ∑ k ∈ χ.support, ∑ k' ∈ χ.support,
          ψ j * χ k * star (ψ j' * χ k') * crossTerm α j k j' k' :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j' ∈ ψ.support, ∑ j ∈ ψ.support, ∑ k ∈ χ.support, ∑ k' ∈ χ.support,
          ψ j * χ k * star (ψ j' * χ k') * crossTerm α j k j' k' := Finset.sum_comm
    _ = crossAmp ψ χ α * star (crossAmp ψ χ α) := by
        unfold crossAmp
        rw [star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ => ?_
        rw [star_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
        simp only [crossTerm, star_mul', star_star]
        ring

/-- **Item 6a.** Every beam-splitter state of two Fock-bounded pure states is Wigner-positive. -/
theorem beamSplitterStatesWignerPositive : BeamSplitterStatesWignerPositive := by
  intro ψ χ hψ hχ
  refine ⟨isState_beamSplitterState hψ hχ, fun α => ?_⟩
  rw [wigner_beamSplitterState, Complex.star_def, Complex.mul_conj]
  have e : (2 / Real.pi * (Complex.normSq (crossAmp ψ χ α) : ℂ)) =
      ((2 / Real.pi * Complex.normSq (crossAmp ψ χ α) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e]
  exact Complex.zero_le_real.2
    (mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) (Complex.normSq_nonneg _))

end F17
