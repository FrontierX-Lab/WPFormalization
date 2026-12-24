import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableLogarithmicNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualPositiveCoverNumericalStability
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableGeometricFibreStructure

/-! Stability of the prestable family from an affine positive logarithmic cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog

open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open ValuedPower PositiveTest

variable {R : Type} [CommRing R] {g m : ℕ}
    (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g m)

set_option maxRecDepth 4300 in
set_option maxHeartbeats 3500000 in
-- The marking comparison runs over the actual normalized components of the fibre.
theorem stable_of_positive [Algebra ℂ R] (hR : 2 < 2 * g + m)
    {ι : Type} (O : ι → F.curve.Opens) (A : Atlas (canonicalLogarithmicLine F) O)
    (hO : iSup O = ⊤) (h : Positive O A) :
    HasFiniteGeometricAutomorphisms F := by
  intro K hK ha y
  let _ : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  let _ : CharZero K := actualPointedPrestableGeometricFibre_charZero y (Spec.algebraMap ℚ R)
  let _ := actualPointedPrestableGeometricFibre_isReduced F y
  let _ := actualPointedPrestableGeometricFibre_isNoetherian F y
  let _ := actualPointedPrestableGeometricFibre_connectedSpace F y
  let T := F.geometricFibres K y
  let _ : IsProper (pullback.snd F.projection y) := T.proper
  obtain ⟨d, ⟨e⟩⟩ := exists_actualPointedPrestableGeometricFibre_componentEnumeration F y
  let f := pullback.fst F.projection y
  let _ : IsAffineHom f := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback F.projection y).flip (inferInstanceAs (IsAffineHom y))
  let α := canonicalLogarithmicLine_baseChangeIso F y
  let B := actualRankOneFrame_pullback O A f α hO
  apply PositiveTest.finite_aut (pullback.snd F.projection y) e (fibreMarks F y)
    _ B (actualPointedPrestableGeometricFibre_section F y) T.nodal T.dimension.le hR T.genus
    (f.iSup_preimage_eq_top hO) (Positive.pull O A hO f α h)
  intro j
  let G := cartesianPrestableFamily F y
  let q := pullback.snd F.projection y
  have hm := actualNormalizationComponentι_comp_normalization q e j
  let β := normalizedLogarithmicSpecialDivisorComparison_of_original G e j
  exact ⟨(Scheme.Modules.pullbackCongr hm.symm).app (canonicalLogarithmicLine G) ≪≫ β⟩

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
