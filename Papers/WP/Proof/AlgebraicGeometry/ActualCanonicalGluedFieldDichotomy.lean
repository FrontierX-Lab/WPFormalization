import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalFieldDichotomy
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalGlobalAffineContraction
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGluedBaseChange

/-! The marked component alternative on geometric fibres of the glued comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves


section Frames

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R]
    {g : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (D : ActualStableCanonicalFiniteFramesArbitraryBase F) (h : 2 < 2 * g)

private abbrev p := F.prestable.projection
private abbrev O (i : Fin D.size) := (D.opens i).val
private abbrev u (i j : Fin D.size) := (actualOpenFrameTransition (O F D) D.frame i j).val
private abbrev a := actualAffineSectionProj_generatedMap (O F D) (u F D) (p F)
  (fun i j => (actualOpenFrameTransition (O F D) D.frame i j).isUnit)
private abbrev c := actualForgetOnlyMarkCanonical_globalImageMap F
  (O F D) D.frame D.covers (fun i => (D.opens i).property) h

set_option maxRecDepth 6200 in
set_option maxHeartbeats 6500000 in
-- An isomorphic affine base may have a different presentation of its coordinate ring.
private theorem affine_change {A : Type} [CommRing A] [IsNoetherianRing A] [Algebra ℂ A]
    (v : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R)) [IsIso v]
    (D' : ActualStableCanonicalFiniteFramesArbitraryBase (cartesianStableFamily F v)) :
    ∃ k : (a (cartesianStableFamily F v) D').image ⟶ (a F D).image, IsIso k ∧
      c (cartesianStableFamily F v) D' h ≫ k = pullback.fst (p F) v ≫ c F D h := by
  obtain ⟨f, rfl⟩ := Spec.map_surjective v
  let _ : Algebra R A := f.hom.toAlgebra
  let _ : Module.Flat R A :=
    RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp
      (inferInstanceAs (Flat (Spec.map f))))
  obtain ⟨k, hk, he⟩ := actualForgetOnlyMarkCanonicalImage_flatBaseChange
    (K := A) F D D' h
  exact ⟨k, hk.isIso_fst_of_isIso (inferInstanceAs (IsIso (Spec.map f))), he⟩

set_option maxRecDepth 6200 in
set_option maxHeartbeats 6500000 in
-- Use the top affine chart and transport the two canonical image maps on that very chart.
private theorem affine_glued (s : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ℂ)) :
    ∃ k : (a F D).image ⟶ actualForgetOnlyMarkCanonicalAffineGlued s F h, IsIso k ∧
      c F D h ≫ k = actualForgetOnlyMarkCanonicalAffineGluedComparison s F h := by
  let S := Spec (CommRingCat.of R)
  let i : S.affineOpens := ⟨⊤, isAffineOpen_top S⟩
  let v := stableAffineOpenBase i
  let _ : IsIso v := by
    change IsIso (isAffineOpen_top S).fromSpec
    rw [IsAffineOpen.fromSpec_top]
    infer_instance
  let _ : IsNoetherianRing Γ(S, i.val) := IsLocallyNoetherian.component_noetherian i
  let _ : Algebra ℂ Γ(S, i.val) := (openGroundConstants s i.val).hom.toAlgebra
  let G := stableFamilyAffineOpen F i
  let E := actualStableCanonicalFiniteFrames_arbitraryBase G
  let b := colimit.ι (actualForgetOnlyMarkCanonicalAffineDiagram s F h) i
  let _ : IsIso b :=
    (actualForgetOnlyMarkCanonicalAffineGlued_cartesian s F h i).isIso_fst_of_isIso
      (inferInstanceAs (IsIso v))
  obtain ⟨k, hk, he⟩ := affine_change (A := Γ(S, i.val)) F D h v E
  let r := stableFamilyAffineOpenTotal F i
  let _ : IsIso r := (IsPullback.of_hasPullback (p F) v).isIso_fst_of_isIso inferInstance
  refine ⟨inv k ≫ b, inferInstance, (cancel_epi r).mp ?_⟩
  have hm : r ≫ c F D h = c (R := Γ(S, i.val)) G E h ≫ k := he.symm
  rw [← Category.assoc, hm, Category.assoc, IsIso.hom_inv_id_assoc]
  exact (actualForgetOnlyMarkCanonicalAffineGluedComparison_chart s F h i).symm

end Frames

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}

/-- The classification holds on the glued canonical image, independently
of any chosen affine presentation or ground algebra structure. -/
theorem actualCanonicalGluedField_dichotomy
    (s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g 1) (h : 2 < 2 * g) :
    IsIso (actualForgetOnlyMarkCanonicalAffineGluedComparison s F h) ∨
    ActualMarkedComponentCollapse (actualForgetOnlyMarkCanonicalAffineGluedComparison s F h)
      (F.prestable.marks 0 (IsLocalRing.closedPoint K)) := by
  let _ : Algebra ℂ K := (Spec.preimage s).hom.toAlgebra
  let D := actualStableCanonicalFiniteFrames_arbitraryBase F
  obtain ⟨u, hu, he⟩ := affine_glued F D h s
  rcases actualCanonicalField_dichotomy F D h with h₁ | h₂
  · left
    rw [← he]
    infer_instance
  · right
    exact h₂.transport (𝟙 _) u _ (he.trans (Category.id_comp _).symm)

/-- For each geometric test of the family the actual pulled comparison is either
invertible or contracts exactly one irreducible component carrying the mark. -/
theorem actualForgetOnlyMarkPulledComparison_field_dichotomy
    {S : Scheme.{0}} [IsLocallyNoetherian S] (s : S ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily S g 1) (h : 2 < 2 * g) (v : Spec (CommRingCat.of K) ⟶ S) :
    IsIso (actualForgetOnlyMarkPulledComparison s F h v) ∨
    ActualMarkedComponentCollapse (actualForgetOnlyMarkPulledComparison s F h v)
      ((cartesianStableFamily F v).prestable.marks 0 (IsLocalRing.closedPoint K)) := by
  have he := actualForgetOnlyMarkGluedBaseChange_comparison s F h v
  rcases actualCanonicalGluedField_dichotomy (v ≫ s) (cartesianStableFamily F v) h with h₁ | h₂
  · left
    rw [← he]
    infer_instance
  · right
    exact h₂.transport (𝟙 _) (actualForgetOnlyMarkGluedBaseChange s F h v).hom _
      (he.trans (Category.id_comp _).symm)

end WP.AlgebraicGeometry.MarkedCurves
