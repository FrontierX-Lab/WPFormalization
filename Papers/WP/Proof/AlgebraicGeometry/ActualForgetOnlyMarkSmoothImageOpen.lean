import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGluedSmoothSection
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkStableLocusOpen

/-! The open of unmarked stability represents smoothness along the image of the marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev p := F.prestable.projection
private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h
private abbrev empty {U V : Scheme.{0}} (_ : U ⟶ V) : Fin 0 → (V ⟶ U) := Fin.elim0

/-- All geometric field tests of the given morphism, on the image of the original section. -/
def actualForgetOnlyMarkSmoothImageTest (f : T ⟶ S) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (w : Spec (CommRingCat.of K) ⟶ T),
    actualSectionSmoothAtFieldTest (q s F h) (actualForgetOnlyMarkContractedSection s F h) (w ≫ f)

set_option maxRecDepth 5200 in
set_option maxHeartbeats 4200000 in
-- Compare the empty markings on the iterated and single geometric fibres.
/-- This criterion also applies to nonreduced and non-Noetherian test schemes. -/
theorem actualForgetOnlyMarkSmoothImageTest_iff_range (f : T ⟶ S) :
    actualForgetOnlyMarkSmoothImageTest s F h f ↔
      Set.range f ⊆ actualForgetOnlyMarkStableLocus F := by
  constructor
  · intro H
    apply (actualForgetOnlyMark_geometricAutomorphisms_iff_range F f).mp
    intro K _ _ w
    let A := actualPointedPrestableForgetLast (n := 0) (cartesianStableFamily F f).prestable
    let r := pullback.snd A.projection w
    let t := pullback.snd (p F) (w ≫ f)
    let E : MarkedFamilyIso r t (fibreMarks A w) (empty t) :=
      ⟨iteratedPullbackIso (p F) f w, iteratedPullbackIso_snd _ _ _, fun i => Fin.elim0 i⟩
    exact E.automorphismEquiv.finite_iff.mpr
      (actualForgetOnlyMarkContractedSection_finite_of_smooth s F h (w ≫ f) (H K w))
  · intro hr K _ _ w
    apply actualForgetOnlyMarkContractedSection_smooth_of_isIso s F h (w ≫ f)
    apply (actualForgetOnlyMarkPulledComparison_isIso_iff_range s F h (w ≫ f)).mpr
    rintro _ ⟨t, rfl⟩
    exact hr ⟨w t, rfl⟩

/-- The contraction over the test is invertible precisely when the image section
passes through smooth points on all its geometric fibres. -/
theorem actualForgetOnlyMarkPulledComparison_isIso_iff_smoothImage (f : T ⟶ S) :
    IsIso (actualForgetOnlyMarkPulledComparison s F h f) ↔
      actualForgetOnlyMarkSmoothImageTest s F h f :=
  (actualForgetOnlyMarkPulledComparison_isIso_iff_range s F h f).trans
    (actualForgetOnlyMarkSmoothImageTest_iff_range s F h f).symm

end WP.AlgebraicGeometry.MarkedCurves
