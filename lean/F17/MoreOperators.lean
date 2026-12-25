module

public import F17.MoreDensity
public import F17.MoreWigner

/-!
# F17, the displacement operator and the parity as unitary operators on `ℓ²(ℕ)`

An orthonormal family `v` of `ℓ²(ℕ)` gives the isometry `isoOf` with `|n⟩ ↦ v n` (Mathlib's
`OrthogonalFamily.linearIsometry`). If the rows `∑ₖ v_k(m) v_k(n)^*` are orthonormal too, it is
unitary (`isoOf_mem_unitary`). The columns of `displacement β` are orthonormal
(`column_orthonormal`), and so are its rows, because `D(β)† = D(-β)` up to signs
(`hasSum_displacement_row`); this gives the unitary `dispOp β` with matrix `displacement β`
(`inner_dispOp`). The parity `(-1)^{a†a}` is the unitary `parityOp`. For any operators `D`, `P`
with these matrices, `D P D†` has the matrix `displacedParity α` of `WignerIsTrace`
(`inner_displacedParityOp`).
-/

open scoped ComplexOrder

@[expose] public noncomputable section

namespace F17

/-! ### Isometries from orthonormal families -/

lemma inner_fock_fock (m n : ℕ) :
    inner ℂ (fockVector m) (fockVector n) = if m = n then (1 : ℂ) else 0 := by
  have h := orthonormal_iff_ite.1 (default : HilbertBasis ℕ ℂ Ell2).orthonormal m n
  simpa only [default_apply] using h

/-- Parseval's identity in the basis of Fock states. -/
lemma hasSum_fock_inner (x y : Ell2) :
    HasSum (fun k => inner ℂ x (fockVector k) * inner ℂ (fockVector k) y) (inner ℂ x y) := by
  have h := (default : HilbertBasis ℕ ℂ Ell2).hasSum_inner_mul_inner x y
  simpa only [default_apply] using h

/-- The isometry `|n⟩ ↦ v n` of an orthonormal family `v`. -/
def isoOf {v : ℕ → Ell2} (hv : Orthonormal ℂ v) : Ell2 →L[ℂ] Ell2 :=
  hv.orthogonalFamily.linearIsometry.toContinuousLinearMap

lemma isoOf_fock {v : ℕ → Ell2} (hv : Orthonormal ℂ v) (n : ℕ) :
    isoOf hv (fockVector n) = v n := by
  rw [isoOf, fockVector, LinearIsometry.coe_toContinuousLinearMap,
    OrthogonalFamily.linearIsometry_apply_single]
  simp

lemma norm_isoOf {v : ℕ → Ell2} (hv : Orthonormal ℂ v) (x : Ell2) : ‖isoOf hv x‖ = ‖x‖ :=
  hv.orthogonalFamily.linearIsometry.norm_map x

/-- If also the rows of `v` are orthonormal, the isometry is unitary. -/
lemma isoOf_mem_unitary {v : ℕ → Ell2} (hv : Orthonormal ℂ v)
    (hrow : ∀ m n, HasSum (fun k => v k m * star (v k n)) (if m = n then 1 else 0)) :
    isoOf hv ∈ unitary (Ell2 →L[ℂ] Ell2) := by
  rw [Unitary.mem_iff]
  constructor
  · refine op_ext fun m n => ?_
    rw [show (star (isoOf hv) * isoOf hv) (fockVector n) =
        ContinuousLinearMap.adjoint (isoOf hv) (isoOf hv (fockVector n)) from rfl,
      ContinuousLinearMap.adjoint_inner_right, isoOf_fock, isoOf_fock,
      show (1 : Ell2 →L[ℂ] Ell2) (fockVector n) = fockVector n from rfl,
      orthonormal_iff_ite.1 hv, inner_fock_fock]
  · refine op_ext fun m n => ?_
    rw [show (isoOf hv * star (isoOf hv)) (fockVector n) =
        isoOf hv (ContinuousLinearMap.adjoint (isoOf hv) (fockVector n)) from rfl,
      ← ContinuousLinearMap.adjoint_inner_left,
      show (1 : Ell2 →L[ℂ] Ell2) (fockVector n) = fockVector n from rfl, inner_fock_fock,
      ← (hrow m n).tsum_eq, ← (hasSum_fock_inner _ _).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      isoOf_fock, inner_fockVector_left, ← inner_conj_symm, inner_fockVector_left]
    rfl

/-! ### The displacement operator -/

/-- The rows of `displacement β` are orthonormal: `D(β) D(β)† = 1`. -/
lemma hasSum_displacement_row (β : ℂ) (m n : ℕ) :
    HasSum (fun k => displacement β m k * star (displacement β n k))
      (if m = n then 1 else 0) := by
  have hs : Summable fun k => star (displacement β k m) * displacement β k n :=
    ((sqSum_displacement β m).1.star).summable_mul (sqSum_displacement β n).1
  have h := hs.hasSum
  rw [displacement_orthonormal] at h
  have hm : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  have e : ∀ k, displacement β m k * star (displacement β n k) =
      (-1) ^ m * (-1) ^ n * (star (displacement β k m) * displacement β k n) := fun k => by
    have h1 := displacement_star β m k
    have h2 := displacement_star β k n
    rw [pow_add] at h1 h2
    rw [h1, h2]
    linear_combination (-(displacement β m k * displacement β k n * (-1) ^ k * (-1) ^ n)) * hm
  refine ((h.mul_left ((-1) ^ m * (-1) ^ n)).congr_fun e).congr_fun ?_ |>.trans ?_
  · exact fun k => rfl
  · split_ifs with hmn
    · subst hmn
      rw [mul_one, hm]
    · rw [mul_zero]

/-- The displacement operator `D(β)`, the unitary with matrix `displacement β`. -/
def dispOp (β : ℂ) : Ell2 →L[ℂ] Ell2 := isoOf (column_orthonormal β)

lemma inner_dispOp (β : ℂ) (m n : ℕ) :
    inner ℂ (fockVector m) (dispOp β (fockVector n)) = displacement β m n := by
  rw [dispOp, isoOf_fock, inner_fockVector_left]
  rfl

lemma dispOp_mem_unitary (β : ℂ) : dispOp β ∈ unitary (Ell2 →L[ℂ] Ell2) :=
  isoOf_mem_unitary _ fun m n => hasSum_displacement_row β m n

lemma norm_dispOp (β : ℂ) (x : Ell2) : ‖dispOp β x‖ = ‖x‖ := norm_isoOf _ x

/-! ### The parity -/

/-- The vectors `(-1)^n |n⟩`. -/
def parityVec (n : ℕ) : Ell2 := ((-1 : ℂ) ^ n) • fockVector n

lemma parityVec_apply (n m : ℕ) : parityVec n m = if m = n then (-1) ^ n else 0 := by
  rw [← inner_fockVector_left, parityVec, inner_smul_right, inner_fock_fock]
  split_ifs <;> simp

lemma parityVec_orthonormal : Orthonormal ℂ parityVec := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [parityVec, parityVec, inner_smul_left, inner_smul_right, inner_fock_fock]
  split_ifs with h
  · subst h
    rw [mul_one, ← Complex.star_def, star_pow, star_neg, star_one, ← mul_pow]
    simp
  · simp

/-- The parity `(-1)^{a†a}`. -/
def parityOp : Ell2 →L[ℂ] Ell2 := isoOf parityVec_orthonormal

lemma inner_parityOp (m n : ℕ) :
    inner ℂ (fockVector m) (parityOp (fockVector n)) = if m = n then (-1) ^ n else 0 := by
  rw [parityOp, isoOf_fock, inner_fockVector_left, parityVec_apply]

lemma parityOp_mem_unitary : parityOp ∈ unitary (Ell2 →L[ℂ] Ell2) := by
  refine isoOf_mem_unitary _ fun m n => ?_
  simp only [parityVec_apply]
  by_cases h : m = n
  · subst h
    have e : ∀ k, (if m = k then (-1 : ℂ) ^ k else 0) * star (if m = k then (-1) ^ k else 0) =
        if k = m then 1 else 0 := fun k => by
      split_ifs with h1 h2 h2
      · subst h1
        rw [star_pow, star_neg, star_one, ← mul_pow]
        simp
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    rw [ite_eq_left rfl]
    exact (hasSum_ite_eq m (1 : ℂ)).congr_fun e
  · rw [ite_eq_right h]
    refine (hasSum_zero).congr_fun fun k => ?_
    split_ifs with h1 h2 <;> simp_all

lemma norm_parityOp (x : Ell2) : ‖parityOp x‖ = ‖x‖ := norm_isoOf _ x

/-! ### The displaced parity -/

/-- For any operators `D`, `P` with the matrices of `D(α)` and `(-1)^{a†a}`, the matrix of
`D P D†` is `displacedParity α`. -/
theorem inner_displacedParityOp {α : ℂ} {D P : Ell2 →L[ℂ] Ell2}
    (hD : ∀ m n, inner ℂ (fockVector m) (D (fockVector n)) = displacement α m n)
    (hP : ∀ m n, inner ℂ (fockVector m) (P (fockVector n)) = if m = n then (-1) ^ n else 0)
    (m n : ℕ) :
    inner ℂ (fockVector m) ((D ∘L P ∘L ContinuousLinearMap.adjoint D) (fockVector n)) =
      displacedParity α m n := by
  have hPs : ∀ k (z : Ell2),
      inner ℂ (fockVector k) (P z) = (-1) ^ k * inner ℂ (fockVector k) z := by
    intro k z
    rw [← ContinuousLinearMap.adjoint_inner_left, ← (hasSum_fock_inner _ _).tsum_eq,
      tsum_eq_single k fun j hj => ?_]
    · rw [ContinuousLinearMap.adjoint_inner_left, hP, ite_eq_left rfl]
    · rw [ContinuousLinearMap.adjoint_inner_left, hP, ite_eq_right (Ne.symm hj), zero_mul]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, ← (hasSum_fock_inner _ _).tsum_eq, displacedParity]
  refine tsum_congr fun k => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hD, hPs, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, hD]
  rw [mul_assoc]
  rfl

end F17
