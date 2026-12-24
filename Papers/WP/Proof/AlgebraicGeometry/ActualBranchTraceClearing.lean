import Papers.WP.Proof.AlgebraicGeometry.ActualBranchVerticalTraceDual

/-! Clear the vertical denominators in the testing half of a trace frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {F L : Type} [Field F] [Field L] [Algebra F L]

variable {A C : Type} [CommRing A] [CommRing C] [Algebra A C]
    [Algebra A F] [Algebra A L] [IsScalarTower A F L]
    [Algebra C L] [IsScalarTower A C L]

theorem clear_trace (M : Submonoid A) [IsLocalization M C] {u v : L}
    (hu : _root_.IsIntegral C u) (hv : _root_.IsIntegral C v) :
    ∃ a b : L, _root_.IsIntegral C a ∧ _root_.IsIntegral A b ∧
      ∀ x : L, u * algebraMap F L (Algebra.trace F L (v * x)) =
        a * algebraMap F L (Algebra.trace F L (b * x)) := by
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M v hv
  obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp (IsLocalization.map_units C m)
  refine ⟨u * algebraMap C L c, m • v, hu.mul isIntegral_algebraMap, hm, ?_⟩
  intro x
  change _ = _ * algebraMap F L (Algebra.trace F L (m.val • v * x))
  rw [smul_mul_assoc, ← IsScalarTower.algebraMap_smul F m.val, map_smul,
    smul_eq_mul, map_mul (algebraMap F L), ← IsScalarTower.algebraMap_apply A F L,
    IsScalarTower.algebraMap_apply A C L, mul_assoc, ← mul_assoc (algebraMap C L c),
    mul_comm (algebraMap C L c), ← map_mul, hc, map_one, one_mul]

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
