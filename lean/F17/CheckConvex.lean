module

public import F17.CheckColumns

/-!
# F17, checks of the definitions: the Wigner function of a general state, and convexity

`Defs.lean` writes the Wigner function as an iterated infinite sum. For every state, also of
infinite Fock support, the sums converge absolutely (`IsState.summable_wigner_inner`,
`IsState.summable_wigner_outer`), so `wigner ρ α` is the number `(2/π) Tr[ρ Π(α)]` and not a
default value. The outer sum is bounded by the trace of the state (`IsState.trace_bound`): factor
the finite blocks of `ρ` as `Bᴴ B` and use Bessel's inequality for the columns of the displacement
operator.

It follows that the Wigner function is affine on states (`wigner_affine`), that the set `D₊` of
Wigner-positive states is convex (`convex_wignerPositive`), and that its extreme points in the
sense of Mathlib are those of the source, defined by midpoints (`mem_extremePoints_iff_midpoint`).
-/

open scoped ComplexOrder Nat MatrixOrder

@[expose] public noncomputable section

namespace F17

variable {ρ ρ' : ℕ → ℕ → ℂ}

/-! ### Finite blocks of a state -/

/-- The quadratic form of a state at `|m⟩ + z|n⟩`. -/
lemma IsState.pair_nonneg (h : IsState ρ) (m n : ℕ) (z : ℂ) :
    0 ≤ ρ m m + star z * ρ n m + (ρ m n * z + star z * ρ n n * z) := by
  have h1 : 0 ≤ (Finsupp.single m 1 + Finsupp.single n z : ℕ →₀ ℂ).sum fun i xi =>
      (Finsupp.single m 1 + Finsupp.single n z : ℕ →₀ ℂ).sum fun j xj =>
        star xi * ρ i j * xj := h.1 _
  simpa [Finsupp.sum_add_index, mul_add, add_mul] using h1

lemma IsState.diag_nonneg (h : IsState ρ) (n : ℕ) : 0 ≤ ρ n n := by
  simpa using h.pair_nonneg n n 0

/-- A state is Hermitian. -/
lemma IsState.star_apply (h : IsState ρ) (m n : ℕ) : star (ρ n m) = ρ m n := by
  have hm := (Complex.nonneg_iff.1 (h.diag_nonneg m)).2
  have hn := (Complex.nonneg_iff.1 (h.diag_nonneg n)).2
  have h1 := (Complex.nonneg_iff.1 (h.pair_nonneg m n 1)).2
  have h2 := (Complex.nonneg_iff.1 (h.pair_nonneg m n Complex.I)).2
  simp at h1 h2
  apply Complex.ext
  · simp
    linarith
  · simp
    linarith

/-- Every finite block of a state has the form `Bᴴ B`. -/
lemma IsState.exists_factor (h : IsState ρ) (G : Finset ℕ) :
    ∃ B : G → ℕ → ℂ, ∀ m ∈ G, ∀ n ∈ G, ρ m n = ∑ k, star (B k m) * B k n := by
  classical
  have hp : (Matrix.of ρ : Matrix ℕ ℕ ℂ).PosSemidef :=
    ⟨by ext m n; exact h.star_apply m n, h.1⟩
  obtain ⟨b, hb⟩ :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hp.submatrix (Subtype.val : G → ℕ)).nonneg
  refine ⟨fun k n => if hn : n ∈ G then b k ⟨n, hn⟩ else 0, fun m hm n hn => ?_⟩
  have h1 := congrFun (congrFun hb ⟨m, hm⟩) ⟨n, hn⟩
  simpa [Matrix.mul_apply, Matrix.star_apply, hm, hn] using h1

lemma diag_re_eq {G : Finset ℕ} {B : G → ℕ → ℂ} {n : ℕ}
    (hB : ρ n n = ∑ k, star (B k n) * B k n) : (ρ n n).re = ∑ k, ‖B k n‖ ^ 2 := by
  have h : ρ n n = ((∑ k, ‖B k n‖ ^ 2 : ℝ) : ℂ) := by
    rw [hB]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, RCLike.star_def, Complex.mul_conj']
  rw [h, Complex.ofReal_re]

lemma IsState.hasSum_diag_re (h : IsState ρ) : HasSum (fun n => (ρ n n).re) 1 := by
  simpa using Complex.hasSum_re h.2

lemma IsState.sum_diag_le (h : IsState ρ) (G : Finset ℕ) : ∑ n ∈ G, (ρ n n).re ≤ 1 :=
  sum_le_hasSum G (fun n _ => (Complex.nonneg_iff.1 (h.diag_nonneg n)).1) h.hasSum_diag_re

/-! ### Convergence of the Wigner series -/

/-- The rows of a state are square-summable, as `|ρ m n|² ≤ ρ m m ρ n n`. -/
lemma IsState.sqSum_row (h : IsState ρ) (m : ℕ) : SqSum fun n => ρ m n := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h.hasSum_diag_re.summable
  obtain ⟨B, hB⟩ := h.exists_factor {m, n}
  have hm : m ∈ ({m, n} : Finset ℕ) := by simp
  have hn : n ∈ ({m, n} : Finset ℕ) := by simp
  have h1 : ‖ρ m n‖ ≤ ∑ k, ‖B k m‖ * ‖B k n‖ := by
    rw [hB m hm n hn]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
    rw [norm_mul, norm_star]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖B k m‖) (fun k => ‖B k n‖)
  rw [← diag_re_eq (hB m hm m hm), ← diag_re_eq (hB n hn n hn)] at h2
  have h3 : (ρ m m).re ≤ 1 := by simpa using h.sum_diag_le {m}
  have h4 := (Complex.nonneg_iff.1 (h.diag_nonneg n)).1
  have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith

/-- **The trace bound**: `∑ₘ |⟨m|ρ D(β)|m⟩| ≤ Tr ρ = 1`, for finite blocks. -/
theorem IsState.trace_bound (h : IsState ρ) (β : ℂ) {F G : Finset ℕ} (hFG : F ⊆ G) :
    ∑ m ∈ F, ‖∑ n ∈ G, ρ m n * displacement β n m‖ ≤ 1 := by
  obtain ⟨B, hB⟩ := h.exists_factor G
  have h1 : ∀ m ∈ F, ‖∑ n ∈ G, ρ m n * displacement β n m‖ ≤
      ∑ k, (‖B k m‖ ^ 2 + ‖∑ n ∈ G, B k n * displacement β n m‖ ^ 2) / 2 := by
    intro m hm
    have e : ∑ n ∈ G, ρ m n * displacement β n m =
        ∑ k, star (B k m) * ∑ n ∈ G, B k n * displacement β n m := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hB m (hFG hm) n hn, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖B k m‖ - ‖∑ n ∈ G, B k n * displacement β n m‖)]
  calc ∑ m ∈ F, ‖∑ n ∈ G, ρ m n * displacement β n m‖
      ≤ ∑ m ∈ F, ∑ k, (‖B k m‖ ^ 2 + ‖∑ n ∈ G, B k n * displacement β n m‖ ^ 2) / 2 :=
        Finset.sum_le_sum h1
    _ = ∑ k, (∑ m ∈ F, ‖B k m‖ ^ 2 +
          ∑ m ∈ F, ‖∑ n ∈ G, B k n * displacement β n m‖ ^ 2) / 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ ∑ k, ∑ n ∈ G, ‖B k n‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have i1 := Finset.sum_le_sum_of_subset_of_nonneg hFG (f := fun m => ‖B k m‖ ^ 2)
          (fun _ _ _ => by positivity)
        have i2 := displacement_bessel β (B k) F G
        linarith
    _ = ∑ n ∈ G, (ρ n n).re := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n hn => (diag_re_eq (hB n hn n hn)).symm
    _ ≤ 1 := h.sum_diag_le G

/-- For a state the inner sums of the Wigner function converge absolutely. -/
theorem IsState.summable_wigner_inner (h : IsState ρ) (β : ℂ) (m : ℕ) :
    Summable fun n => ρ m n * displacement β n m :=
  (h.sqSum_row m).summable_mul (sqSum_displacement β m).1

/-- For a state the outer sum of the Wigner function converges absolutely. -/
theorem IsState.summable_wigner_outer (h : IsState ρ) (β : ℂ) :
    Summable fun m => ‖∑' n, ρ m n * displacement β n m‖ := by
  refine summable_of_sum_le (fun _ => norm_nonneg _) (c := 1) fun F => ?_
  have ht : Filter.Tendsto (fun G : Finset ℕ => ∑ m ∈ F, ‖∑ n ∈ G, ρ m n * displacement β n m‖)
      Filter.atTop (nhds (∑ m ∈ F, ‖∑' n, ρ m n * displacement β n m‖)) :=
    tendsto_finsetSum _ fun m _ => (h.summable_wigner_inner β m).hasSum.norm
  exact le_of_tendsto ht
    ((Filter.eventually_ge_atTop F).mono fun G hG => h.trace_bound β hG)

/-- The Wigner function of a state as the sum of an absolutely convergent series. -/
theorem IsState.hasSum_wigner (h : IsState ρ) (α : ℂ) :
    HasSum (fun m => 2 / Real.pi * ((∑' n, ρ m n * displacement (2 * α) n m) * (-1) ^ m))
      (wigner ρ α) := by
  have hs : Summable fun m => (∑' n, ρ m n * displacement (2 * α) n m) * (-1) ^ m := by
    refine Summable.of_norm ((h.summable_wigner_outer (2 * α)).congr fun m => ?_)
    simp
  have e : ∑' m, ∑' n, ρ m n * (displacement (2 * α) n m * (-1) ^ m) =
      ∑' m, (∑' n, ρ m n * displacement (2 * α) n m) * (-1) ^ m := by
    refine tsum_congr fun m => ?_
    rw [← tsum_mul_right]
    exact tsum_congr fun n => by ring
  unfold wigner
  rw [e]
  exact hs.hasSum.mul_left _

/-- The Wigner function is affine on the states. -/
theorem wigner_affine (h : IsState ρ) (h' : IsState ρ') (a b : ℝ) (α : ℂ) :
    wigner (a • ρ + b • ρ') α = a * wigner ρ α + b * wigner ρ' α := by
  have h1 := ((h.hasSum_wigner α).mul_left (a : ℂ)).add ((h'.hasSum_wigner α).mul_left (b : ℂ))
  rw [← h1.tsum_eq]
  unfold wigner
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have e : ∑' n, (a • ρ + b • ρ') m n * (displacement (2 * α) n m * (-1) ^ m) =
      (a * ∑' n, ρ m n * displacement (2 * α) n m +
        b * ∑' n, ρ' m n * displacement (2 * α) n m) * (-1) ^ m := by
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← ((h.summable_wigner_inner (2 * α) m).mul_left _).tsum_add
        ((h'.summable_wigner_inner (2 * α) m).mul_left _), ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    ring
  rw [e]
  ring

/-! ### Convexity and extreme points -/

/-- A convex combination of states is a state. -/
lemma IsState.convex_comb (h : IsState ρ) (h' : IsState ρ') {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : IsState (a • ρ + b • ρ') := by
  refine ⟨fun v => ?_, ?_⟩
  · have e : ∑ m ∈ v.support, ∑ n ∈ v.support, star (v m) * (a • ρ + b • ρ') m n * v n =
        a * ∑ m ∈ v.support, ∑ n ∈ v.support, star (v m) * ρ m n * v n +
          b * ∑ m ∈ v.support, ∑ n ∈ v.support, star (v m) * ρ' m n * v n := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      ring
    rw [e]
    exact add_nonneg (mul_nonneg (Complex.zero_le_real.2 ha) (h.1 v))
      (mul_nonneg (Complex.zero_le_real.2 hb) (h'.1 v))
  · have h1 := (h.2.mul_left (a : ℂ)).add (h'.2.mul_left (b : ℂ))
    have e : (a : ℂ) * 1 + b * 1 = 1 := by
      rw [mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
    rw [e] at h1
    exact h1

/-- **The set `D₊` of Wigner-positive states is convex.** -/
theorem convex_wignerPositive : Convex ℝ WignerPositive := by
  intro ρ h ρ' h' a b ha hb hab
  refine ⟨h.1.convex_comb h'.1 ha hb hab, fun α => ?_⟩
  rw [wigner_affine h.1 h'.1]
  exact add_nonneg (mul_nonneg (Complex.zero_le_real.2 ha) (h.2 α))
    (mul_nonneg (Complex.zero_le_real.2 hb) (h'.2 α))

/-- In a convex set, the extreme points of Mathlib, defined by open segments, are the points that
are the midpoint of two points of the set only in the trivial way. -/
theorem mem_extremePoints_iff_midpoint_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (σ : E) : σ ∈ Set.extremePoints ℝ S ↔
      σ ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, σ = (1 / 2 : ℝ) • (x + y) → x = σ ∧ y = σ := by
  rw [mem_extremePoints]
  refine and_congr_right fun _ => ⟨fun h x hx y hy e => h x hx y hy
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [e, smul_add]⟩, fun h => ?_⟩
  have key : ∀ x ∈ S, ∀ y ∈ S, ∀ a b : ℝ, 1 / 2 ≤ a → 0 < b → a + b = 1 → a • x + b • y = σ →
      x = σ := by
    intro x hx y hy a b ha hb hab e
    refine (h x hx ((2 * a - 1) • x + (2 * b) • y)
      (hS hx hy (by linarith) (by linarith) (by linarith)) ?_).1
    rw [← e]
    module
  rintro x hx y hy ⟨a, b, ha, hb, hab, e⟩
  rcases le_total (1 / 2) a with h2 | h2
  · have ex := key x hx y hy a b h2 hb hab e
    refine ⟨ex, ?_⟩
    have : b • y = b • σ := by
      have e' : a • σ + b • y = a • σ + b • σ := by
        rw [← add_smul, hab, one_smul]
        nth_rewrite 1 [← ex]
        exact e
      exact add_left_cancel e'
    exact smul_right_injective E hb.ne' this
  · have ey := key y hy x hx b a (by linarith) ha (by linarith) (by rw [add_comm]; exact e)
    refine ⟨?_, ey⟩
    have : a • x = a • σ := by
      have e' : a • x + b • σ = a • σ + b • σ := by
        rw [← add_smul, hab, one_smul]
        nth_rewrite 1 [← ey]
        exact e
      exact add_right_cancel e'
    exact smul_right_injective E ha.ne' this

/-- **The extreme points of `D₊` are those of the source**: `σ ∈ D₊` is extreme if and only if
`σ = (ρ₁ + ρ₂)/2` with `ρ₁, ρ₂ ∈ D₊` forces `ρ₁ = ρ₂ = σ`. -/
theorem mem_extremePoints_iff_midpoint (σ : ℕ → ℕ → ℂ) :
    σ ∈ Set.extremePoints ℝ WignerPositive ↔ σ ∈ WignerPositive ∧
      ∀ ρ₁ ∈ WignerPositive, ∀ ρ₂ ∈ WignerPositive,
        σ = (1 / 2 : ℝ) • (ρ₁ + ρ₂) → ρ₁ = σ ∧ ρ₂ = σ :=
  mem_extremePoints_iff_midpoint_of_convex convex_wignerPositive σ

end F17
