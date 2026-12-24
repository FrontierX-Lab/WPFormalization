import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkAffineSmoothSection
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGluedBaseChange

/-! Detect geometric stability on the original glued contraction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g : ℕ}
    (s : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g)

private abbrev p := F.prestable.projection
private abbrev q := actualForgetOnlyMarkCanonicalAffineGluedProjection s F h
private abbrev empty {U V : Scheme.{0}} (_ : U ⟶ V) : Fin 0 → (V ⟶ U) := Fin.elim0

set_option maxRecDepth 6300 in
set_option maxHeartbeats 8200000 in
-- Identify the point of the original affine contraction with the pullback of the glued point.
/-- The image of the mark is smooth only if the underlying geometric curve is stable. -/
theorem actualForgetOnlyMarkContractedSection_finite_of_smooth
    {K : Type} [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S)
    (hs : actualSectionSmoothAtFieldTest (q s F h)
      (actualForgetOnlyMarkContractedSection s F h) y) :
    let r := pullback.snd (p F) y
    Finite (MarkedFamilyIso r r (empty r) (empty r)) := by
  let k := IsLocalRing.closedPoint K
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (y k))
  let i : S.affineOpens := ⟨U, hU⟩
  let a := stableAffineOpenBase i
  have hRange : Set.range y ⊆ Set.range a := by
    let : Subsingleton ↥(Spec (CommRingCat.of K)) :=
      PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField K)
    rintro _ ⟨z, rfl⟩
    rw [show z = k from Subsingleton.elim _ _]
    change y k ∈ Set.range i.property.fromSpec
    rw [i.property.range_fromSpec]
    exact hx
  let w := IsOpenImmersion.lift a y hRange
  have hw : w ≫ a = y := IsOpenImmersion.lift_fac _ _ _
  let _ : IsNoetherianRing Γ(S, i.val) := IsLocallyNoetherian.component_noetherian i
  let _ : Algebra ℂ Γ(S, i.val) := (openGroundConstants s i.val).hom.toAlgebra
  let J := stableFamilyAffineOpen F i
  let D := actualStableCanonicalFiniteFrames_arbitraryBase J
  let b := colimit.ι (actualForgetOnlyMarkCanonicalAffineDiagram s F h) i
  let d := actualForgetOnlyMarkCanonicalAffineComparison s F h i
  let C := actualForgetOnlyMarkCanonicalAffineGluedComparison s F h
  have hc : d ≫ b = stableFamilyAffineOpenTotal F i ≫ C :=
    (actualForgetOnlyMarkCanonicalAffineGluedComparison_chart s F h i).symm
  have ht : J.prestable.marks 0 ≫ stableFamilyAffineOpenTotal F i = a ≫ F.prestable.marks 0 :=
    cartesianMarks_fst (p F) a F.prestable.marks F.prestable.section_eq 0
  have hm : (J.prestable.marks 0 ≫ d) ≫ b = a ≫ actualForgetOnlyMarkContractedSection s F h := by
    rw [Category.assoc, hc, ← Category.assoc, ht, Category.assoc]
    rfl
  have hu : actualSectionSmoothAtFieldTest (q s F h) (actualForgetOnlyMarkContractedSection s F h)
      (w ≫ a) := by rw [hw]; exact hs
  have hJ := actualSectionSmoothAtFieldTest_cartesian
    (actualForgetOnlyMarkCanonicalAffineGlued_cartesian s F h i) hm w hu
  let r := pullback.snd (pullback.snd (p F) a) w
  let t := pullback.snd (p F) (w ≫ a)
  let E : MarkedFamilyIso r t (empty r) (empty t) :=
    ⟨iteratedPullbackIso (p F) a w, iteratedPullbackIso_snd _ _ _, fun j => Fin.elim0 j⟩
  have hr : Finite (MarkedFamilyIso r r (empty r) (empty r)) :=
    actualForgetOnlyMarkCanonicalAffineImage_finite_of_smoothSection J D h w hJ
  have hf := E.automorphismEquiv.finite_iff.mp hr
  unfold t at hf
  rw [hw] at hf
  exact hf

end WP.AlgebraicGeometry.MarkedCurves
