import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGaloisValuationFinite

/-! Extend a complex valuation ring along a field extension, retaining the base ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable (A F L : Type) [CommRing A] [IsDomain A] [ValuationRing A] [Algebra ℂ A]
    [Field F] [Field L] [Algebra A F] [IsFractionRing A F] [Algebra F L] [Algebra A L]
    [IsScalarTower A F L]

theorem prolongation :
    ∃ W : ValuationSubring L, CharZero (IsLocalRing.ResidueField W) ∧
      ∀ b : F, algebraMap F L b ∈ W ↔ b ∈ Set.range (algebraMap A F) := by
  obtain ⟨W, hW, h⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap A L)
  let f := (algebraMap A L).codRestrict W.toSubring hW
  let g := (IsLocalRing.residue W).comp (f.comp (algebraMap ℂ A))
  refine ⟨W, ⟨fun n m he => ?_⟩, fun b => ⟨fun hb => ?_, ?_⟩⟩
  · apply Nat.cast_injective (R := ℂ)
    apply g.injective
    rwa [map_natCast, map_natCast]
  · by_cases hz : b = 0
    · exact ⟨0, by rw [hz, map_zero]⟩
    rcases ValuationRing.isInteger_or_isInteger A b with ha | ⟨a, ha⟩
    · exact ha
    have hu : IsUnit (f a) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨_, hb⟩, ?_⟩
      apply Subtype.ext
      change algebraMap A L a * algebraMap F L b = 1
      rw [IsScalarTower.algebraMap_apply A F L, ha, ← map_mul, inv_mul_cancel₀ hz, map_one]
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp (IsUnit.of_map f a hu)
    refine ⟨c, ?_⟩
    have h' := congrArg (algebraMap A F) hc
    rw [map_mul, ha, map_one] at h'
    exact mul_left_cancel₀ (inv_ne_zero hz) (h'.trans (inv_mul_cancel₀ hz).symm)
  · rintro ⟨a, rfl⟩
    rw [← IsScalarTower.algebraMap_apply A F L]
    exact hW a

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
