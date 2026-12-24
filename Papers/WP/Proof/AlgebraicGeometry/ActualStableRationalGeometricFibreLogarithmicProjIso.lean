import Papers.WP.Proof.AlgebraicGeometry.ActualStablePrimeLogarithmicComparisonsFromOriginal

/-! The actual logarithmic Proj of every original geometric stable fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [Algebra ℚ R] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev Z := Spec (CommRingCat.of R)
private abbrev K (z : Z (R := R)) := ↥((Z (R := R)).residueField z)
private abbrev residueMap (z : Z (R := R)) := (Z (R := R)).fromSpecResidueField z
private abbrev extension (z : Z (R := R)) := Spec.algebraMap (K z) (AlgebraicClosure (K z))
private abbrev G (z : Z (R := R)) :=
  cartesianStableFamily (cartesianStableFamily F (residueMap z)) (extension z)
private abbrev A (z : Z (R := R)) := actualStableLogarithmicFiniteFrames_arbitraryBase (G F z)

/-- Over every original geometric prime, the original family is recovered from its actual
logarithmic section grading, with its original projection to that geometric residue field. -/
theorem exists_actualStableRationalGeometricFibreLogarithmicProjIso
    (hRange : 2 < 2 * g + n) (z : Z (R := R)) :
    let D := actualStableLogarithmicSectionAlgebra_grade_arbitraryBase (G F z) (A F z)
    ∃ e : Proj D ≅ (G F z).prestable.curve,
      e.hom ≫ (G F z).prestable.projection = gradedProjToCoefficients D := by
  let h := actualStableRationalGeometricFibresLogProj_hasAffinePositiveCover F hRange z
  exact ⟨actualStableLogarithmicGroundProj_reconstruction_arbitraryBase (G F z) (A F z) h,
    actualStableLogarithmicGroundProj_reconstruction_over_arbitraryBase (G F z) (A F z) h⟩

end WP.AlgebraicGeometry.MarkedCurves
