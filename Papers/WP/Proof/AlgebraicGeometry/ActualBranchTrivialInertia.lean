import Papers.WP.Proof.AlgebraicGeometry.ActualBranchIntegralFractions

/-! Divisible scalar values and residue characteristic zero force trivial inertia. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {F L Γ : Type} [Field F] [Field L] [Algebra F L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)

theorem powers_residue (σ : L ≃ₐ[F] L) (h : ∀ x : L, v x ≤ 1 → v (σ x - x) < 1)
    {x : L} (hx : v x = 1) (n : ℕ) : v ((σ ^ n) x - x) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := v.map_add_eq_of_lt_right (x := (σ ^ n) x - x) (y := x) (by rwa [hx])
    rw [sub_add_cancel, hx] at hn
    have he := v.map_add_lt (h _ hn.le) ih
    rw [sub_add_sub_cancel] at he
    rw [pow_succ']
    exact he

theorem orbit_sum (σ : L ≃ₐ[F] L) (h : ∀ x : L, v x ≤ 1 → v (σ x - x) < 1)
    {x : L} (hx : v (σ x - x) = 1) (n : ℕ) :
    v ((σ ^ n) x - x - n * (σ x - x)) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := v.map_add_lt (powers_residue v σ h hx n) ih
    rw [map_sub] at he
    rw [pow_succ, Nat.cast_succ, AlgEquiv.mul_apply]
    convert he using 2
    ring

variable [FiniteDimensional F L]

theorem trivial_inertia (hℕ : ∀ n : ℕ, n ≠ 0 → v n = 1)
    (hv : ∀ (n : ℕ), 0 < n → ∀ b : F, ∃ c : F,
      v (algebraMap F L c) ^ n = v (algebraMap F L b))
    (σ : L ≃ₐ[F] L)
    (h : ∀ y : L, (∀ τ : L ≃ₐ[F] L, v (τ y) ≤ 1) → v (σ y - y) < 1) :
    σ = 1 := by
  ext x
  change σ x = x
  by_contra he
  obtain ⟨a, ha⟩ := scalar_unit v F hv (sub_ne_zero.mpr he)
  let z := algebraMap F L a * x
  have hz : v (σ z - z) = 1 := by
    unfold z
    rw [map_mul, σ.commutes, ← mul_sub, ha]
  have hs := orbit_sum v σ (fun _ hx => integral_residue_extension v hℕ σ h hx)
    hz (orderOf σ)
  rw [pow_orderOf_eq_one, AlgEquiv.one_apply, sub_self, zero_sub, v.map_neg, map_mul,
    hℕ _ (orderOf_pos σ).ne', hz, one_mul] at hs
  exact lt_irrefl _ hs

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
