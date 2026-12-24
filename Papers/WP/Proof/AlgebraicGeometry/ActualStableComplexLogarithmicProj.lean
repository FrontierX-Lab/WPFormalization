import Papers.WP.Proof.AlgebraicGeometry.ActualStableFiniteProjectionArbitraryLocal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicProjLocalCover

/-! The original logarithmic Proj over arbitrary complex affine bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [Algebra ℂ R] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
  (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

/-- The actual affine positive logarithmic cover for all stable types
over every affine complex ground, in the given original frames. -/
theorem actualStableComplexLogarithmicProj_affinePositiveCover
    (hRange : 2 < 2 * g + n) :
    actualStableLogarithmicProj_hasAffinePositiveCover_arbitraryBase F A := by
  let : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  apply actualStableLogarithmicProj_affinePositiveCover_of_localCovers F A hRange
  intro z
  let D := Localization.AtPrime z.asIdeal
  let : Algebra ℂ D := ((algebraMap R D).comp (algebraMap ℂ R)).toAlgebra
  let G := cartesianStableFamily F (Spec.algebraMap R D)
  exact actualStableFiniteProjectionAfterLocalCover G

/-- An original stable family over an arbitrary affine complex ground
is recovered from its own logarithmic section algebra, over the same base. -/
theorem exists_actualStableComplexLogarithmicProjIso
    (hRange : 2 < 2 * g + n) :
    let D := actualStableLogarithmicSectionAlgebra_grade_arbitraryBase F A
    ∃ e : Proj D ≅ F.prestable.curve,
      e.hom ≫ F.prestable.projection = gradedProjToCoefficients D := by
  let h := actualStableComplexLogarithmicProj_affinePositiveCover F A hRange
  exact ⟨actualStableLogarithmicGroundProj_reconstruction_arbitraryBase F A h,
    actualStableLogarithmicGroundProj_reconstruction_over_arbitraryBase F A h⟩

end WP.AlgebraicGeometry.MarkedCurves
