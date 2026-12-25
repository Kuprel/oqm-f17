module

public import F17.MoreOperators

/-!
# F17, the Wigner function of every state is `(2/π) Tr[ρ Π(α)]`

`Defs.lean` defines `wigner ρ α` as an iterated series: first over `n`, then over `m`. For every
state both levels converge absolutely (`IsState.summable_wigner_inner`,
`IsState.summable_wigner_outer` of `F17/CheckConvex.lean`). The double series over `(m, n)` is
not used, and its absolute convergence is not claimed.

Here the value is identified with the trace. Let `T` be the density operator of `ρ` and `B` a
bounded operator. With `S = √T` (Mathlib's continuous functional calculus),
`⟨bₙ, T B bₙ⟩ = ⟨S bₙ, S B bₙ⟩`, and `S` and `S B` are Hilbert–Schmidt (`hasSum_adjoint_sq`).
Expanding in a second basis and exchanging the two absolutely convergent sums (`trace_swap`)
shows that `∑ₙ ⟨bₙ, T B bₙ⟩` has the same sum in every Hilbert basis (`exists_trace`). In the
Fock basis the inner sum is Parseval's expansion `⟨eₘ, T B eₘ⟩ = ∑ₙ ρ_{mn} B_{nm}`
(`hasSum_inner_mul_op`), which is the inner series of `wigner` for `B = D(α) (-1)^{a†a} D(α)†`
(`wignerIsTraceForStates`).
-/

open scoped ComplexOrder

@[expose] public noncomputable section

namespace F17

/-! ### Hilbert–Schmidt operators -/

lemma summable_sq_prod {X : Ell2 →L[ℂ] Ell2} (b c : HilbertBasis ℕ ℂ Ell2)
    (hX : Summable fun m => ‖X (b m)‖ ^ 2) :
    Summable fun p : ℕ × ℕ => ‖inner ℂ (c p.2) (X (b p.1))‖ ^ 2 :=
  (summable_prod_of_nonneg fun p =>
    (by positivity : (0 : ℝ) ≤ ‖inner ℂ (c p.2) (X (b p.1))‖ ^ 2)).2
    ⟨fun m => (c.hasSum_norm_inner_sq (X (b m))).summable,
      hX.congr fun m => ((c.hasSum_norm_inner_sq (X (b m))).tsum_eq).symm⟩

/-- `∑ₖ ‖X† cₖ‖² = ∑ₘ ‖X bₘ‖²`: both are `∑_{m,k} |⟨cₖ, X bₘ⟩|²`. -/
lemma hasSum_adjoint_sq {X : Ell2 →L[ℂ] Ell2} (b c : HilbertBasis ℕ ℂ Ell2)
    (hX : Summable fun m => ‖X (b m)‖ ^ 2) :
    HasSum (fun k => ‖ContinuousLinearMap.adjoint X (c k)‖ ^ 2) (∑' m, ‖X (b m)‖ ^ 2) := by
  have hs := summable_sq_prod b c hX
  have hrow : ∀ m, HasSum (fun k => ‖inner ℂ (c k) (X (b m))‖ ^ 2) (‖X (b m)‖ ^ 2) := fun m =>
    c.hasSum_norm_inner_sq (X (b m))
  have hcol : ∀ k, HasSum (fun m => ‖inner ℂ (c k) (X (b m))‖ ^ 2)
      (‖ContinuousLinearMap.adjoint X (c k)‖ ^ 2) := fun k =>
    (b.hasSum_norm_inner_sq _).congr_fun fun m => by
      rw [← ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]
  have e := (hs.hasSum.prod_fiberwise hrow).tsum_eq
  rw [e]
  exact ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 hs.hasSum).prod_fiberwise hcol

lemma summable_trace_family {X Y : Ell2 →L[ℂ] Ell2} (b c : HilbertBasis ℕ ℂ Ell2)
    (hX : Summable fun m => ‖X (b m)‖ ^ 2) (hY : Summable fun m => ‖Y (b m)‖ ^ 2) :
    Summable fun p : ℕ × ℕ => inner ℂ (X (b p.1)) (c p.2) * inner ℂ (c p.2) (Y (b p.1)) := by
  refine Summable.of_norm_bounded
    (((summable_sq_prod b c hX).add (summable_sq_prod b c hY)).div_const 2) fun p => ?_
  rw [norm_mul, norm_inner_symm]
  have := two_mul_le_add_sq ‖inner ℂ (c p.2) (X (b p.1))‖ ‖inner ℂ (c p.2) (Y (b p.1))‖
  linarith

/-- **Exchange of the two sums of a trace**: for Hilbert–Schmidt `X`, `Y` and Hilbert bases `b`,
`c`, `∑ₘ ⟨X bₘ, Y bₘ⟩ = ∑ₖ ⟨Y† cₖ, X† cₖ⟩`, both absolutely convergent. -/
lemma trace_swap {X Y : Ell2 →L[ℂ] Ell2} (b c : HilbertBasis ℕ ℂ Ell2)
    (hX : Summable fun m => ‖X (b m)‖ ^ 2) (hY : Summable fun m => ‖Y (b m)‖ ^ 2) :
    ∃ s, HasSum (fun m => inner ℂ (X (b m)) (Y (b m))) s ∧
      HasSum (fun k => inner ℂ (ContinuousLinearMap.adjoint Y (c k))
        (ContinuousLinearMap.adjoint X (c k))) s := by
  have hs := summable_trace_family b c hX hY
  have hrow : ∀ m, HasSum (fun k => inner ℂ (X (b m)) (c k) * inner ℂ (c k) (Y (b m)))
      (inner ℂ (X (b m)) (Y (b m))) := fun m => c.hasSum_inner_mul_inner _ _
  have hcol : ∀ k, HasSum (fun m => inner ℂ (X (b m)) (c k) * inner ℂ (c k) (Y (b m)))
      (inner ℂ (ContinuousLinearMap.adjoint Y (c k)) (ContinuousLinearMap.adjoint X (c k))) :=
    fun k => (b.hasSum_inner_mul_inner _ _).congr_fun fun m => by
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
      ring
  have h2 : HasSum (fun q : ℕ × ℕ => inner ℂ (X (b q.2)) (c q.1) * inner ℂ (c q.1) (Y (b q.2)))
      (∑' p : ℕ × ℕ, inner ℂ (X (b p.1)) (c p.2) * inner ℂ (c p.2) (Y (b p.1))) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.2 hs.hasSum
  exact ⟨_, hs.hasSum.prod_fiberwise hrow, h2.prod_fiberwise hcol⟩

lemma summable_sq_comp {S : Ell2 →L[ℂ] Ell2} (B : Ell2 →L[ℂ] Ell2) (b : HilbertBasis ℕ ℂ Ell2)
    (hS : Summable fun n => ‖S (b n)‖ ^ 2) : Summable fun n => ‖B (S (b n))‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hS.mul_left (‖B‖ ^ 2))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm _) 2

/-- **The trace of `T B`**: for a positive operator `T` of finite trace and a bounded operator
`B`, the series `∑ₙ ⟨bₙ, T B bₙ⟩` converges to the same sum in every Hilbert basis `b`. -/
theorem exists_trace {T : Ell2 →L[ℂ] Ell2} (hT : T.IsPositive) {t : ℝ}
    (h0 : HasSum (fun n => (inner ℂ (fockVector n) (T (fockVector n))).re) t)
    (B : Ell2 →L[ℂ] Ell2) :
    ∃ s, ∀ b : HilbertBasis ℕ ℂ Ell2, HasSum (fun n => inner ℂ (b n) (T (B (b n)))) s := by
  set S := CFC.sqrt T with hSdef
  have hS : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)
  have hSS : S * S = T :=
    CFC.sqrt_mul_sqrt_self T (ContinuousLinearMap.nonneg_iff_isPositive.2 hT)
  have hadj : ContinuousLinearMap.adjoint S = S := hS.adjoint_eq
  have hsym : ∀ x y, inner ℂ (S x) y = inner ℂ x (S y) := fun x y => hS.isSymmetric x y
  have hT' : ∀ x y, inner ℂ x (T y) = inner ℂ (S x) (S y) := fun x y => by
    rw [← hSS, show (S * S) y = S (S y) from rfl, hsym]
  have hHS : ∀ b : HilbertBasis ℕ ℂ Ell2, Summable fun n => ‖S (b n)‖ ^ 2 := fun b => by
    have h := hasSum_basis_of_isPositive hT h0 b
    have h' : HasSum (fun n => ((‖S (b n)‖ ^ 2 : ℝ) : ℂ)) (t : ℂ) := h.congr_fun fun n => by
      rw [hT', inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    exact (Complex.hasSum_ofReal.1 h').summable
  have hBS : ∀ b : HilbertBasis ℕ ℂ Ell2,
      Summable fun n => ‖ContinuousLinearMap.adjoint (S ∘L B) (b n)‖ ^ 2 := fun b => by
    rw [ContinuousLinearMap.adjoint_comp, hadj]
    exact summable_sq_comp _ b (hHS b)
  have hSB : ∀ b : HilbertBasis ℕ ℂ Ell2, Summable fun n => ‖(S ∘L B) (b n)‖ ^ 2 := fun b => by
    have h := hasSum_adjoint_sq b b (hBS b)
    rw [ContinuousLinearMap.adjoint_adjoint] at h
    exact h.summable
  have key : ∀ b c : HilbertBasis ℕ ℂ Ell2, ∀ s,
      HasSum (fun n => inner ℂ (S (b n)) ((S ∘L B) (b n))) s →
      HasSum (fun n => inner ℂ (S (c n)) ((S ∘L B) (c n))) s := by
    intro b c s hb
    obtain ⟨s1, h1, h2⟩ := trace_swap (X := S) (Y := S ∘L B) b c (hHS b) (hSB b)
    obtain ⟨s2, h3, h4⟩ := trace_swap (X := ContinuousLinearMap.adjoint (S ∘L B))
      (Y := ContinuousLinearMap.adjoint S) c c (hBS c) (by rw [hadj]; exact hHS c)
    rw [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.adjoint_adjoint] at h4
    rw [hb.unique h1, h2.unique h3]
    exact h4
  have e : ∀ b : HilbertBasis ℕ ℂ Ell2, ∀ n,
      inner ℂ (b n) (T (B (b n))) = inner ℂ (S (b n)) ((S ∘L B) (b n)) := fun b n => hT' _ _
  obtain ⟨s, hs, -⟩ := trace_swap (X := S) (Y := S ∘L B) default default (hHS default)
    (hSB default)
  exact ⟨s, fun b => (key default b s hs).congr_fun (e b)⟩

/-- In the Fock basis, `⟨eₘ, T B eₘ⟩ = ∑ₙ ⟨eₘ, T eₙ⟩ ⟨eₙ, B eₘ⟩` (Parseval). -/
lemma hasSum_inner_mul_op {T : Ell2 →L[ℂ] Ell2} (hT : IsSelfAdjoint T) (B : Ell2 →L[ℂ] Ell2)
    (m : ℕ) : HasSum (fun n => inner ℂ (fockVector m) (T (fockVector n)) *
      inner ℂ (fockVector n) (B (fockVector m)))
      (inner ℂ (fockVector m) (T (B (fockVector m)))) := by
  have hsym : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y) := fun x y => hT.isSymmetric x y
  rw [← hsym]
  exact (hasSum_fock_inner _ _).congr_fun fun n => by rw [hsym]

/-- **The Wigner function of every state is `(2/π) Tr[ρ Π(α)]`.** -/
theorem wignerIsTraceForStates : WignerIsTraceForStates := by
  intro ρ h α
  have e : ∀ m, ∑' n, ρ m n * (displacement (2 * α) n m * (-1) ^ m) =
      (∑' n, ρ m n * displacement (2 * α) n m) * (-1) ^ m := fun m => by
    rw [← tsum_mul_right]
    exact tsum_congr fun n => by ring
  have hin : ∀ m, Summable fun n => ρ m n * (displacement (2 * α) n m * (-1) ^ m) := fun m =>
    ((h.summable_wigner_inner (2 * α) m).mul_right ((-1) ^ m)).congr fun n => by ring
  have hout : Summable fun m => ∑' n, ρ m n * (displacement (2 * α) n m * (-1) ^ m) := by
    refine Summable.of_norm ((h.summable_wigner_outer (2 * α)).congr fun m => ?_)
    rw [e, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  refine ⟨hin, hout, ⟨dispOp α, dispOp_mem_unitary α, inner_dispOp α⟩,
    ⟨parityOp, parityOp_mem_unitary, inner_parityOp⟩,
    fun D P hD hP => ⟨inner_displacedParityOp hD hP, fun T hT hmat b => ?_⟩⟩
  set B := D ∘L P ∘L ContinuousLinearMap.adjoint D with hBdef
  have hB : ∀ m n, inner ℂ (fockVector n) (B (fockVector m)) =
      displacement (2 * α) n m * (-1) ^ m := fun m n => by
    rw [hBdef, inner_displacedParityOp hD hP, displacedParity_eq]
  have h0 : HasSum (fun n => (inner ℂ (fockVector n) (T (fockVector n))).re) 1 := by
    have h1 := Complex.reCLM.hasSum (hT.2 default)
    simpa only [default_apply, Complex.reCLM_apply, Complex.one_re] using h1
  obtain ⟨s, hs⟩ := exists_trace hT.1 h0 B
  have hF := hs default
  simp only [default_apply] at hF
  have hw : wigner ρ α = 2 / Real.pi * s := by
    unfold wigner
    congr 1
    rw [← hF.tsum_eq]
    refine tsum_congr fun m => ?_
    rw [← (hasSum_inner_mul_op hT.1.isSelfAdjoint B m).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [← hmat, hB]
  rw [hw]
  exact (hs b).mul_left _

end F17
