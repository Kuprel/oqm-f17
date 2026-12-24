module

public import F17.CheckBeamSplitter
public import F17.CheckConvex
public import F17.CheckWigner

/-!
# F17, checks of the definitions: summary

`Defs.lean` gives the displacement operator and the beam splitter by closed formulas for their
matrix elements. This file states in one place that the definitions are those of the source
(arXiv:2512.14831):

* `eq_displacement_iff`: `displacement α` is the only matrix `D` with `⟨0|D|0⟩ = e^{-|α|²/2}`,
  `a D = D (a + α)` and `D a† = (a† - α*) D`, the defining properties of `exp(α a† - α* a)`;
* `eq_beamSplitter_iff`: `beamSplitter` is the only matrix `U` with `U|0, 0⟩ = |0, 0⟩`,
  `U a† = ((a† - b†)/√2) U` and `U b† = ((a† + b†)/√2) U`, the defining properties of
  `exp(π/4 (a† b - a b†))`;
* `wigner_ketBra_eq_source`: the Wigner function of `|m⟩⟨n|` is the one given in the source;
* in `F17/CheckConvex.lean`: for every state the series of the Wigner function converges
  (`IsState.hasSum_wigner`), the set `D₊` of Wigner-positive states is convex
  (`convex_wignerPositive`), and its extreme points are those of the source, which defines them by
  midpoints (`mem_extremePoints_iff_midpoint`).

In matrix elements `⟨m|a = √(m+1) ⟨m+1|`, `⟨m|a† = √m ⟨m-1|`, `a|n⟩ = √n |n-1⟩` and
`a†|n⟩ = √(n+1) |n+1⟩`. A term with `m - 1` for `m = 0`, or `n - 1` for `n = 0`, is absent: its
factor `√0` vanishes.
-/

open scoped ComplexOrder Nat

@[expose] public noncomputable section

namespace F17

/-- **The displacement operator** is determined by its vacuum element and its two ladder relations,
and `displacement α` has these properties. -/
theorem eq_displacement_iff (α : ℂ) (D : ℕ → ℕ → ℂ) : D = displacement α ↔
    D 0 0 = Real.exp (-‖α‖ ^ 2 / 2) ∧
    (∀ m n : ℕ, ((√(m + 1) : ℝ) : ℂ) * D (m + 1) n =
      ((√n : ℝ) : ℂ) * D m (n - 1) + α * D m n) ∧
    (∀ m n : ℕ, ((√(n + 1) : ℝ) : ℂ) * D m (n + 1) =
      ((√m : ℝ) : ℂ) * D (m - 1) n - star α * D m n) := by
  constructor
  · rintro rfl
    exact ⟨displacement_vacuum α, displacement_annihilation α, displacement_creation α⟩
  · rintro ⟨h0, h1, h2⟩
    exact displacement_unique α D h0 h1 h2

/-- **The balanced beam splitter** is determined by its action on the vacuum and on the two creation
operators, and `beamSplitter` has these properties. Here `U j k m n = ⟨m, n|U|j, k⟩`. -/
theorem eq_beamSplitter_iff (U : ℕ → ℕ → ℕ → ℕ → ℂ) : U = beamSplitter ↔
    (∀ m n, U 0 0 m n = if m = 0 ∧ n = 0 then 1 else 0) ∧
    (∀ j k m n : ℕ, ((√(j + 1) : ℝ) : ℂ) * U (j + 1) k m n =
      (((√m : ℝ) : ℂ) * U j k (m - 1) n - ((√n : ℝ) : ℂ) * U j k m (n - 1)) / (√2 : ℝ)) ∧
    (∀ j k m n : ℕ, ((√(k + 1) : ℝ) : ℂ) * U j (k + 1) m n =
      (((√m : ℝ) : ℂ) * U j k (m - 1) n + ((√n : ℝ) : ℂ) * U j k m (n - 1)) / (√2 : ℝ)) := by
  constructor
  · rintro rfl
    exact ⟨beamSplitter_vacuum, beamSplitter_creation_left, beamSplitter_creation_right⟩
  · rintro ⟨h0, h1, h2⟩
    exact beamSplitter_unique U h0 h1 h2

/-- **The Wigner function of `|m⟩⟨n|`** is the one of the source, equation `wigner_funcion_fock_mn`:
the Laguerre formula for `m ≤ n`, and the complex conjugate of `W_{|n⟩⟨m|}` for `n ≤ m`. -/
theorem wigner_ketBra_eq_source (m n : ℕ) (α : ℂ) :
    (m ≤ n → wigner (ketBra m n) α =
      2 / Real.pi * (-1) ^ m * (√((m ! : ℝ) / n !) : ℝ) * (2 * α) ^ (n - m) *
        (laguerre m (n - m) (4 * ‖α‖ ^ 2) : ℝ) * Real.exp (-2 * ‖α‖ ^ 2)) ∧
    (n ≤ m → wigner (ketBra m n) α =
      star (2 / Real.pi * (-1) ^ n * (√((n ! : ℝ) / m !) : ℝ) * (2 * α) ^ (m - n) *
        (laguerre n (m - n) (4 * ‖α‖ ^ 2) : ℝ) * Real.exp (-2 * ‖α‖ ^ 2))) :=
  ⟨fun h => wigner_ketBra_laguerre h α, fun h => by
    rw [wigner_ketBra_star n m, wigner_ketBra_laguerre h]⟩

end F17
