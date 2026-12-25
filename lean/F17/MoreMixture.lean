module

public import F17.MoreOperators

/-!
# F17, mixtures of vectors: their states and their Wigner functions

Let `a : ι → ℓ²(ℕ)` be a countable family with `∑ₗ ‖aₗ‖² = w`, and `ρ_{mn} = ∑ₗ aₗ(m) aₗ(n)^*`,
the matrix of `∑ₗ |aₗ⟩⟨aₗ|`. Then `ρ` is positive semidefinite with trace `w` (`isState_mixture`
for `w = 1`), and its Wigner function, the iterated series of `Defs.lean`, is
`(2/π) ∑ₗ ⟨aₗ, D(2α) (-1)^{a†a} aₗ⟩` (`mixture_wigner`). Both exchanges of summation are
justified by explicit summable majorants; `D(2α) (-1)^{a†a}` is the unitary `wigOp α`.
-/

open scoped ComplexOrder

@[expose] public noncomputable section

namespace F17

/-- The unitary `D(2α) (-1)^{a†a}`. -/
def wigOp (α : ℂ) : Ell2 →L[ℂ] Ell2 := dispOp (2 * α) ∘L parityOp

lemma parityOp_fock (m : ℕ) : parityOp (fockVector m) = ((-1 : ℂ) ^ m) • fockVector m := by
  rw [parityOp, isoOf_fock]
  rfl

lemma inner_wigOp (α : ℂ) (n m : ℕ) :
    inner ℂ (fockVector n) (wigOp α (fockVector m)) = displacement (2 * α) n m * (-1) ^ m := by
  rw [wigOp, ContinuousLinearMap.comp_apply, parityOp_fock, map_smul, inner_smul_right,
    inner_dispOp]
  ring

lemma norm_wigOp (α : ℂ) (x : Ell2) : ‖wigOp α x‖ = ‖x‖ := by
  rw [wigOp, ContinuousLinearMap.comp_apply, norm_dispOp, norm_parityOp]

lemma norm_inner_wigOp_le (α : ℂ) (x y : Ell2) : ‖inner ℂ x (wigOp α y)‖ ≤ ‖x‖ * ‖y‖ :=
  (norm_inner_le_norm _ _).trans_eq (by rw [norm_wigOp])

variable {ι : Type*} {a : ι → Ell2} {w : ℝ} {ρ : ℕ → ℕ → ℂ}

/-- `∑_{(l, m)} |aₗ(m)|² = ∑ₗ ‖aₗ‖²`. -/
lemma hasSum_mixture_sq (ha : HasSum (fun l => ‖a l‖ ^ 2) w) :
    HasSum (fun p : ι × ℕ => ‖a p.1 p.2‖ ^ 2) w := by
  have hrow : ∀ l, HasSum (fun m => ‖a l m‖ ^ 2) (‖a l‖ ^ 2) := fun l => hasSum_norm_sq (a l)
  have hs : Summable fun p : ι × ℕ => ‖a p.1 p.2‖ ^ 2 :=
    (summable_prod_of_nonneg fun p => (by positivity : (0 : ℝ) ≤ ‖a p.1 p.2‖ ^ 2)).2
      ⟨fun l => (hrow l).summable, ha.summable.congr fun l => ((hrow l).tsum_eq).symm⟩
  have h1 := hs.hasSum
  rwa [(h1.prod_fiberwise hrow).unique ha] at h1

lemma hasSum_mixture_sq' (ha : HasSum (fun l => ‖a l‖ ^ 2) w) :
    HasSum (fun p : ℕ × ι => ‖a p.2 p.1‖ ^ 2) w :=
  (Equiv.prodComm ℕ ι).hasSum_iff.2 (hasSum_mixture_sq ha)

/-- The trace of a mixture is `∑ₗ ‖aₗ‖²`. -/
lemma mixture_trace (ha : HasSum (fun l => ‖a l‖ ^ 2) w)
    (hρ : ∀ m n, HasSum (fun l => a l m * star (a l n)) (ρ m n)) :
    HasSum (fun m => ρ m m) (w : ℂ) := by
  have h2 := Complex.hasSum_ofReal.2 (hasSum_mixture_sq' ha)
  refine h2.prod_fiberwise fun m => (hρ m m).congr_fun fun l => ?_
  rw [Complex.star_def, Complex.mul_conj']
  push_cast
  rfl

/-- A mixture is positive semidefinite. -/
lemma mixture_quad_nonneg (hρ : ∀ m n, HasSum (fun l => a l m * star (a l n)) (ρ m n))
    (s : Finset ℕ) (v : ℕ → ℂ) : 0 ≤ ∑ m ∈ s, ∑ n ∈ s, star (v m) * ρ m n * v n := by
  have h : HasSum (fun l => (∑ m ∈ s, star (v m) * a l m) * star (∑ n ∈ s, star (v n) * a l n))
      (∑ m ∈ s, ∑ n ∈ s, star (v m) * ρ m n * v n) := by
    have h1 := hasSum_sum fun m (_ : m ∈ s) => hasSum_sum fun n (_ : n ∈ s) =>
      ((hρ m n).mul_left (star (v m))).mul_right (v n)
    refine h1.congr_fun fun l => ?_
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [star_mul', star_star]
    ring
  exact h.nonneg fun l => mul_star_self_nonneg _

/-- A mixture of total weight one is a state. -/
theorem isState_mixture (ha : HasSum (fun l => ‖a l‖ ^ 2) 1)
    (hρ : ∀ m n, HasSum (fun l => a l m * star (a l n)) (ρ m n)) : IsState ρ := by
  refine ⟨fun v => mixture_quad_nonneg hρ v.support v, ?_⟩
  have h := mixture_trace ha hρ
  rwa [Complex.ofReal_one] at h

/-- The inner series of the Wigner function of a mixture. -/
lemma mixture_wigner_inner (α : ℂ) (ha : HasSum (fun l => ‖a l‖ ^ 2) w)
    (hρ : ∀ m n, HasSum (fun l => a l m * star (a l n)) (ρ m n)) (m : ℕ) :
    HasSum (fun n => ρ m n * (displacement (2 * α) n m * (-1) ^ m))
      (∑' l, a l m * inner ℂ (a l) (wigOp α (fockVector m))) := by
  set B := wigOp α
  have h2 := (hasSum_mixture_sq' ha).summable
  have hB : Summable fun n => ‖inner ℂ (fockVector n) (B (fockVector m))‖ ^ 2 :=
    (hasSum_norm_sq (B (fockVector m))).summable.congr fun n => by rw [inner_fockVector_left]
  have hdom : Summable fun p : ℕ × ι =>
      (‖inner ℂ (fockVector p.1) (B (fockVector m))‖ ^ 2 * ‖a p.2 m‖ ^ 2 + ‖a p.2 p.1‖ ^ 2) / 2 :=
    ((Summable.mul_of_nonneg hB (h2.prod_factor m) (fun n => by positivity)
      (fun l => by positivity)).add h2).div_const 2
  have hg : Summable fun p : ℕ × ι =>
      a p.2 m * star (a p.2 p.1) * inner ℂ (fockVector p.1) (B (fockVector m)) := by
    refine Summable.of_norm_bounded hdom fun p => ?_
    rw [norm_mul, norm_mul, norm_star]
    have := two_mul_le_add_sq (‖inner ℂ (fockVector p.1) (B (fockVector m))‖ * ‖a p.2 m‖)
      ‖a p.2 p.1‖
    nlinarith [norm_nonneg (a p.2 m), norm_nonneg (a p.2 p.1),
      norm_nonneg (inner ℂ (fockVector p.1) (B (fockVector m)))]
  have hn : ∀ n, HasSum (fun l => a l m * star (a l n) * inner ℂ (fockVector n) (B (fockVector m)))
      (ρ m n * (displacement (2 * α) n m * (-1) ^ m)) := fun n => by
    rw [← inner_wigOp]
    exact (hρ m n).mul_right _
  have hl : ∀ l, HasSum (fun n => a l m * star (a l n) * inner ℂ (fockVector n) (B (fockVector m)))
      (a l m * inner ℂ (a l) (B (fockVector m))) := fun l => by
    refine ((hasSum_fock_inner (a l) (B (fockVector m))).mul_left (a l m)).congr_fun fun n => ?_
    rw [inner_fockVector_right]
    ring
  have h3 : HasSum (fun q : ι × ℕ => a q.1 m * star (a q.1 q.2) *
      inner ℂ (fockVector q.2) (B (fockVector m))) _ :=
    (Equiv.prodComm ι ℕ).hasSum_iff.2 hg.hasSum
  have e := (h3.prod_fiberwise hl).tsum_eq
  rw [e]
  exact hg.hasSum.prod_fiberwise hn

/-- **The Wigner function of a mixture** `∑ₗ |aₗ⟩⟨aₗ|` is `(2/π) ∑ₗ ⟨aₗ, D(2α) (-1)^{a†a} aₗ⟩`. -/
theorem mixture_wigner (α : ℂ) (ha : HasSum (fun l => ‖a l‖ ^ 2) w)
    (hρ : ∀ m n, HasSum (fun l => a l m * star (a l n)) (ρ m n)) :
    HasSum (fun l => 2 / Real.pi * inner ℂ (a l) (wigOp α (a l))) (wigner ρ α) := by
  set B := wigOp α
  set Bs := ContinuousLinearMap.adjoint B
  have h1 := (hasSum_mixture_sq ha).summable
  have hBs : Summable fun p : ι × ℕ => ‖inner ℂ (fockVector p.2) (Bs (a p.1))‖ ^ 2 := by
    have hrow : ∀ l, HasSum (fun m => ‖inner ℂ (fockVector m) (Bs (a l))‖ ^ 2) (‖Bs (a l)‖ ^ 2) :=
      fun l => (hasSum_norm_sq (Bs (a l))).congr_fun fun m => by rw [inner_fockVector_left]
    refine (summable_prod_of_nonneg fun p => (by positivity :
      (0 : ℝ) ≤ ‖inner ℂ (fockVector p.2) (Bs (a p.1))‖ ^ 2)).2
      ⟨fun l => (hrow l).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun l => by positivity) (fun l => ?_)
      (ha.summable.mul_left (‖Bs‖ ^ 2))
    rw [(hrow l).tsum_eq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (Bs.le_opNorm _) 2
  have hh : Summable fun p : ι × ℕ => a p.1 p.2 * inner ℂ (a p.1) (B (fockVector p.2)) := by
    refine Summable.of_norm_bounded ((h1.add hBs).div_const 2) fun p => ?_
    rw [norm_mul, ← ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]
    have := two_mul_le_add_sq ‖a p.1 p.2‖ ‖inner ℂ (fockVector p.2) (Bs (a p.1))‖
    linarith
  have hl : ∀ l, HasSum (fun m => a l m * inner ℂ (a l) (B (fockVector m)))
      (inner ℂ (a l) (B (a l))) := fun l => by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    refine (hasSum_fock_inner (Bs (a l)) (a l)).congr_fun fun m => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_fockVector_left]
    ring
  have h3 : HasSum (fun q : ℕ × ι => a q.2 q.1 * inner ℂ (a q.2) (B (fockVector q.1)))
      (∑' p : ι × ℕ, a p.1 p.2 * inner ℂ (a p.1) (B (fockVector p.2))) :=
    (Equiv.prodComm ℕ ι).hasSum_iff.2 hh.hasSum
  have hcol : ∀ m, HasSum (fun l => a l m * inner ℂ (a l) (B (fockVector m)))
      (∑' l, a l m * inner ℂ (a l) (B (fockVector m))) := fun m =>
    (h3.summable.prod_factor m).hasSum
  have hw : wigner ρ α =
      2 / Real.pi * ∑' p : ι × ℕ, a p.1 p.2 * inner ℂ (a p.1) (B (fockVector p.2)) := by
    unfold wigner
    rw [← (h3.prod_fiberwise hcol).tsum_eq]
    congr 1
    exact tsum_congr fun m => (mixture_wigner_inner α ha hρ m).tsum_eq
  rw [hw]
  exact (hh.hasSum.prod_fiberwise hl).mul_left _

end F17
