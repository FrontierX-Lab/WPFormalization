import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedJacobian

/-! An actual smooth neighborhood containing the original Weierstrass marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Algebra
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type) [CommRing R] (A B : R)

private abbrev S := normalizedChartRing R A B 1
private abbrev P := markedChartPresentation R A B
private abbrev d := (P R A B).jacobian

/-- The actual marked chart localized at its derivative determinant. -/
abbrev SmoothMarkRing := Localization.Away (d R A B)

/-- The marked localization is standard smooth of relative dimension one over the original base. -/
theorem smoothMarkRing_standardSmooth :
    IsStandardSmoothOfRelativeDimension 1 R (SmoothMarkRing R A B) := by
  exact normalizedChartSmoothRing_standardSmooth R A B 1 2 (by decide)

/-- The actual inclusion of the smooth marked neighborhood in the original cubic. -/
def smoothMarkIntoCurve : Spec (CommRingCat.of (SmoothMarkRing R A B)) ⟶ projectiveCurve R A B :=
  normalizedChartSmoothIntoCurve R A B 1 2 (by decide)

private def localizedMarkEvaluation : SmoothMarkRing R A B →+* R :=
  Localization.awayLift (normalizedMarkedEvaluation R A B) (d R A B)
    (by rw [normalizedMarkedEvaluation_jacobian]; exact isUnit_one)

/-- A lift of the original mark to the actual smooth neighborhood. -/
def smoothMarkLift : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (SmoothMarkRing R A B)) :=
  Spec.map (CommRingCat.ofHom (localizedMarkEvaluation R A B))

private theorem localizedMarkEvaluation_base (r : S R A B) :
    localizedMarkEvaluation R A B (algebraMap (S R A B) (SmoothMarkRing R A B) r) =
      normalizedMarkedEvaluation R A B r :=
  IsLocalization.Away.lift_eq (g := normalizedMarkedEvaluation R A B) (d R A B)
    (by rw [normalizedMarkedEvaluation_jacobian]; exact isUnit_one) r

theorem smoothMarkLift_factor : smoothMarkLift R A B ≫ smoothMarkIntoCurve R A B = mark R A B := by
  rw [smoothMarkLift, smoothMarkIntoCurve, normalizedChartSmoothIntoCurve, mark,
    ← Category.assoc, ← Spec.map_comp,
    ← Category.assoc, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change localizedMarkEvaluation R A B
    (algebraMap (S R A B) (SmoothMarkRing R A B) (normalizedChartEquiv R A B 1 a)) =
      markChartEvaluation R A B a
  rw [localizedMarkEvaluation_base]
  change markChartEvaluation R A B
    ((normalizedChartEquiv R A B 1).symm (normalizedChartEquiv R A B 1 a)) = _
  rw [RingEquiv.symm_apply_apply]

/-- The Jacobian localization is an actual open neighborhood of the marked section. -/
theorem smoothMarkIntoCurve_isOpenImmersion : IsOpenImmersion (smoothMarkIntoCurve R A B) :=
  normalizedChartSmoothIntoCurve_isOpenImmersion R A B 1 2 (by decide)

theorem smoothMarkIntoCurve_relativeDimensionOne :
    SmoothOfRelativeDimension 1 (smoothMarkIntoCurve R A B ≫ toBase R A B) :=
  normalizedChartSmoothIntoCurve_relativeDimensionOne R A B 1 2 (by decide)

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
