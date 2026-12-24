import Papers.WP.Proof.AlgebraicGeometry.ActualBranchValuationBalance

/-! Simultaneous integral fractional coordinates in residue characteristic zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {F L Γ : Type} [Field F] [Field L] [Algebra F L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)

theorem simultaneous_shift (hℕ : ∀ n : ℕ, n ≠ 0 → v n = 1) {I : Type} [Finite I] (a : I → L) :
    ∃ n : ℕ, ∀ i, 1 ≤ v (a i + n) := by
  by_contra! h
  choose f hf using h
  have hlt (n m : ℕ) (he : f n = f m) (hm : m < n) : False := by
    have hn := hf n
    rw [he] at hn
    have hd := v.map_sub_lt hn (hf m)
    rw [add_sub_add_left_eq_sub, ← Nat.cast_sub hm.le, hℕ _ (by omega)] at hd
    exact lt_irrefl _ hd
  have hi : Function.Injective f := by
    intro n m he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact hlt m n he.symm h'
    · exact hlt n m he h'
  let : Finite ℕ := Finite.of_injective f hi
  exact not_finite ℕ

theorem inverse_residue {a b : L} (ha : v a = 1)
    (h : v (b⁻¹ - a⁻¹) < 1) : v (b - a) < 1 := by
  have he := v.map_add_eq_of_lt_right
    (x := b⁻¹ - a⁻¹) (y := a⁻¹) (by rwa [map_inv₀, ha, inv_one])
  rw [sub_add_cancel, map_inv₀, map_inv₀, ha, inv_one, inv_eq_one] at he
  have hn : b ≠ 0 := (map_ne_zero v).mp (he.trans_ne one_ne_zero)
  have hn' : a ≠ 0 := (map_ne_zero v).mp (ha.trans_ne one_ne_zero)
  rwa [inv_sub_inv hn hn', map_div₀, map_mul, he, ha, one_mul, div_one,
    v.map_sub_swap] at h

variable [FiniteDimensional F L]

theorem integral_residue_extension (hℕ : ∀ n : ℕ, n ≠ 0 → v n = 1) (σ : L ≃ₐ[F] L)
    (h : ∀ y : L, (∀ τ : L ≃ₐ[F] L, v (τ y) ≤ 1) → v (σ y - y) < 1)
    {x : L} (hx : v x ≤ 1) : v (σ x - x) < 1 := by
  obtain ⟨n, hn⟩ := simultaneous_shift v hℕ (fun τ : L ≃ₐ[F] L => τ x)
  have hn' : v (n : L) ≤ 1 := by
    by_cases hz : n = 0
    · simp [hz]
    · exact (hℕ n hz).le
  have he : v (x + n) = 1 :=
    le_antisymm (v.map_add_le hx hn') (hn (AlgEquiv.refl))
  have h' := h (x + n)⁻¹ (fun τ => by
    rw [map_inv₀, map_add, map_natCast, map_inv₀]
    exact inv_le_one_of_one_le₀ (hn τ))
  rw [map_inv₀, map_add, map_natCast] at h'
  simpa only [add_sub_add_right_eq_sub] using inverse_residue v he h'

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
