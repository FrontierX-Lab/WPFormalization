import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGluedBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFieldMarkLiftOnComponent
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSingularConductorLocus

/-! Smoothness at the actual image of the mark in the fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T X Y : Scheme.{0}} {K : Type} [Field K]

/-- Smoothness at the section of a geometric fibre, independent of the choice of lift. -/
def actualSectionSmoothAtFieldTest (p : X ⟶ S) (s : S ⟶ X)
    (y : Spec (CommRingCat.of K) ⟶ S) : Prop :=
  ∀ w : Spec (CommRingCat.of K) ⟶ pullback p y,
    w ≫ pullback.fst p y = y ≫ s → w ≫ pullback.snd p y = 𝟙 _ →
    SmoothAt (pullback.snd p y) (w (IsLocalRing.closedPoint K))

/-- The field test on a Cartesian family is the actual field test on the original family. -/
theorem actualSectionSmoothAtFieldTest_cartesian
    {p : X ⟶ S} {q : Y ⟶ T} {i : Y ⟶ X} {f : T ⟶ S}
    (H : IsPullback i q p f) {s : S ⟶ X} {t : T ⟶ Y} (ht : t ≫ i = f ≫ s)
    (y : Spec (CommRingCat.of K) ⟶ T) (hs : actualSectionSmoothAtFieldTest p s (y ≫ f)) :
    actualSectionSmoothAtFieldTest q t y := by
  intro w hw he
  let P := (IsPullback.of_hasPullback q y).paste_horiz H
  let E := P.isoPullback
  have h₁ : (w ≫ E.hom) ≫ pullback.fst p (y ≫ f) = (y ≫ f) ≫ s := by
    have a : E.hom ≫ pullback.fst p (y ≫ f) = pullback.fst q y ≫ i :=
      P.isoPullback_hom_fst
    rw [Category.assoc, a, ← Category.assoc, hw, Category.assoc, ht, Category.assoc]
  have h₂ : (w ≫ E.hom) ≫ pullback.snd p (y ≫ f) = 𝟙 _ := by
    rw [Category.assoc, show E.hom ≫ pullback.snd p (y ≫ f) = pullback.snd q y from
      P.isoPullback_hom_snd, he]
  have h := actualSmoothAt_etaleLift (pullback.snd p (y ≫ f)) E.hom
    (x := w (IsLocalRing.closedPoint K)) (hs _ h₁ h₂)
  rwa [show E.hom ≫ pullback.snd p (y ≫ f) = pullback.snd q y from P.isoPullback_hom_snd] at h

variable [IsLocallyNoetherian S] {g : ℕ} (s : S ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h

set_option maxRecDepth 5200 in
set_option maxHeartbeats 3800000 in
-- Identify the pullback section by both of its projections before transporting smoothness.
/-- An invertible geometric comparison carries the marked point to a smooth point. -/
theorem actualForgetOnlyMarkContractedSection_smooth_of_isIso
    [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S)
    (hi : IsIso (actualForgetOnlyMarkPulledComparison s F h y)) :
    actualSectionSmoothAtFieldTest (q s F h) (actualForgetOnlyMarkContractedSection s F h) y := by
  intro w hw he
  let _ : CharZero K := actualPointedPrestableGeometricFibre_charZero y (s ≫ Spec.algebraMap ℚ ℂ)
  let A := cartesianStableFamily F y
  let _ : IsProper A.prestable.projection := A.prestable.proper
  let k := IsLocalRing.closedPoint K
  let x := A.prestable.marks 0 k
  let D : IrreducibleComponent A.prestable.curve :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  have hx : x ∈ D.val := mem_irreducibleComponent
  have hs := (actualStableFieldMark_lift_on_normalizedComponent A 0 D hx).2
  let c := actualForgetOnlyMarkPulledComparison s F h y
  have hc : c ≫ pullback.snd (q s F h) y = A.prestable.projection := pullback.lift_snd _ _ _
  have hwc : A.prestable.marks 0 ≫ c = w := by
    refine (actualForgetOnlyMarkContractedSection_pullback s F h y).trans ?_
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans hw.symm
    · exact (pullback.lift_snd _ _ _).trans he.symm
  rw [← hwc]
  exact smoothAt_open_image A.prestable.projection (pullback.snd (q s F h) y) c hc hs

end WP.AlgebraicGeometry.MarkedCurves
