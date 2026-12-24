import Papers.WP.Proof.AlgebraicGeometry.ActualBranchIntegralTraceFrame

/-! Intersecting the horizontal and vertical rings inside a common fraction field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open Polynomial

variable {A U C F L : Type} [Field F] [Field L] [Algebra F L] [CommRing A]
    [Algebra A F] [Algebra A L] [IsScalarTower A F L]
    [CommRing U] [IsDomain U] [IsIntegrallyClosed U] [Algebra U F] [IsFractionRing U F]
    [Algebra U L] [IsScalarTower U F L]
    [CommRing C] [IsDomain C] [IsIntegrallyClosed C] [Algebra C F] [IsFractionRing C F]
    [Algebra C L] [IsScalarTower C F L]

theorem integral_intersection
    (h : ∀ b : F, b ∈ Set.range (algebraMap U F) → b ∈ Set.range (algebraMap C F) →
      b ∈ Set.range (algebraMap A F))
    {x : L} (hu : _root_.IsIntegral U x) (hc : _root_.IsIntegral C x) :
    _root_.IsIntegral A x := by
  have hl : minpoly F x ∈ lifts (algebraMap A F) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro n
    apply h
    · rw [minpoly.isIntegrallyClosed_eq_field_fractions' F hu, coeff_map]
      exact Set.mem_range_self _
    · rw [minpoly.isIntegrallyClosed_eq_field_fractions' F hc, coeff_map]
      exact Set.mem_range_self _
  obtain ⟨p, hp, _, hm⟩ :=
    lifts_and_natDegree_eq_and_monic hl (minpoly.monic (hu.tower_top (A := F)))
  refine ⟨p, hm, ?_⟩
  change aeval x p = 0
  rw [← aeval_map_algebraMap F, hp, minpoly.aeval]

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
