import Papers.WP.Proof.AlgebraicGeometry.ActualClosedNodeBranchCover
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedRestOfCurveComponent
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeBranchIntersection
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralStalkComponent
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalBranchSupportComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedClosedImmersionRange
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothCurveStalk
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! The schematic intersection of a reduced closed component of a
nodal curve with the rest of the curve is reduced on the actual étale node chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.ComponentStability WP.Geometry.NodeIntersection WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem actualBranch_component_unique {A U : Scheme.{0}} (p : A ⟶ U)
    [IsClosedImmersion p] (hDom : ∀ x : A, IsDomain (A.presheaf.stalk x))
    (u : U) (W : Set U) (hW : W ∈ irreducibleComponents U ∧ u ∈ W)
    (V : Set U) (hV : V ∈ irreducibleComponents U ∧ u ∈ V)
    (hWR : W ⊆ Set.range p) (hVR : V ⊆ Set.range p) : W = V := by
  obtain ⟨v, hv⟩ := hWR hW.2
  let : IsDomain (A.presheaf.stalk v) := hDom v
  have hp := p.isClosedEmbedding.isEmbedding
  have eq := actual_uniqueComponent_of_integralStalk v (p ⁻¹' W) (p ⁻¹' V)
    (component_preimage_of_embedding p hp W hW.1 hWR)
    (component_preimage_of_embedding p hp V hV.1 hVR)
    (show p v ∈ W from hv.symm ▸ hW.2) (show p v ∈ V from hv.symm ▸ hV.2)
  rw [← Set.image_preimage_eq_of_subset hWR, ← Set.image_preimage_eq_of_subset hVR, eq]

private def pullbackClosedIntersectionIso {A B X U : Scheme.{0}} (f : U ⟶ X)
    (i : A ⟶ X) (j : B ⟶ X) :
    pullback (pullback.fst f i) (pullback.fst f j) ≅ pullback f (pullback.fst i j ≫ i) :=
  (pullbackRightPullbackFstIso f j (pullback.fst f i)).trans
    ((pullback.congrHom (pullback.condition (f := f) (g := i)) rfl).trans (pullbackAssoc f i i j))

private def pullbackIso_of_overIsos {A B C D V : Scheme.{0}}
    (p : A ⟶ V) (q : B ⟶ V) (s : C ⟶ V) (t : D ⟶ V)
    (i : A ≅ C) (j : B ≅ D) (hi : i.hom ≫ s = p) (hj : j.hom ≫ t = q) :
    pullback p q ≅ pullback s t :=
  ((IsPullback.of_hasPullback p q).of_iso
    (fst' := pullback.fst p q ≫ i.hom) (snd' := pullback.snd p q ≫ j.hom)
    (Iso.refl _) i j (Iso.refl _)
    (by simp) (by simp) (by simpa using hi.symm) (by simpa using hj.symm)).isoPullback

private theorem equalIntersectionRanges_of_openRestrict {X Y U A B : Scheme.{0}}
    (i : A ⟶ X) (j : B ⟶ Y) (f : U ⟶ X) (g : U ⟶ Y) (V : U.Opens)
    (h : (V : Set U) ∩ f ⁻¹' Set.range i = (V : Set U) ∩ g ⁻¹' Set.range j) :
    Set.range (pullback.fst (V.ι ≫ f) i) = Set.range (pullback.fst (V.ι ≫ g) j) := by
  rw [Scheme.Pullback.range_fst, Scheme.Pullback.range_fst]
  ext v
  constructor
  · intro hv
    exact ((Set.ext_iff.mp h v.val).mp ⟨v.property, hv⟩).2
  · intro hv
    exact ((Set.ext_iff.mp h v.val).mpr ⟨v.property, hv⟩).2

private theorem nodeChart_reducedIntersection_ordered {K : Type} [Field K] {X U A B : Scheme.{0}}
    (i : A ⟶ X) (j : B ⟶ X) [IsClosedImmersion i] [IsClosedImmersion j]
    [IsReduced A] [IsReduced B] [IsLocallyNoetherian A] [IsLocallyNoetherian B]
    (f : U ⟶ X) (g : U ⟶ NodeModel K) [Etale f] [Etale g] (V : U.Opens)
    (h : ((V : Set U) ∩ f ⁻¹' Set.range i =
        (V : Set U) ∩ g ⁻¹' Set.range (affineLeft K)) ∧
      ((V : Set U) ∩ f ⁻¹' Set.range j =
        (V : Set U) ∩ g ⁻¹' Set.range (affineRight K)) ∨
      ((V : Set U) ∩ f ⁻¹' Set.range i =
        (V : Set U) ∩ g ⁻¹' Set.range (affineRight K)) ∧
      ((V : Set U) ∩ f ⁻¹' Set.range j =
        (V : Set U) ∩ g ⁻¹' Set.range (affineLeft K))) :
    IsReduced (pullback (V.ι ≫ f) (pullback.fst i j ≫ i)) := by
  let u := V.ι ≫ f
  let v := V.ι ≫ g
  let p := pullback.fst u i
  let q := pullback.fst u j
  let L := pullback.fst v (affineLeft K)
  let R := pullback.fst v (affineRight K)
  let : IsReduced (pullback u i) := WP.AlgebraicGeometry.actualEtale_isReduced (pullback.snd u i)
  let : IsReduced (pullback u j) := WP.AlgebraicGeometry.actualEtale_isReduced (pullback.snd u j)
  let : IsReduced (pullback v (affineLeft K)) :=
    WP.AlgebraicGeometry.actualEtale_isReduced (pullback.snd v (affineLeft K))
  let : IsReduced (pullback v (affineRight K)) :=
    WP.AlgebraicGeometry.actualEtale_isReduced (pullback.snd v (affineRight K))
  let : IsReduced (pullback L R) := actualEtaleNodeBranchIntersection_isReduced v
  let e := (pullbackClosedIntersectionIso u i j).symm
  suffices hIso : Nonempty (pullback p q ≅ pullback L R) from
    isReduced_of_isOpenImmersion (e.trans hIso.some).hom
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · obtain ⟨a, ha⟩ := reducedClosedImmersion_exists_iso_of_range_eq p L
      (equalIntersectionRanges_of_openRestrict i (affineLeft K) f g V h₁)
    obtain ⟨b, hb⟩ := reducedClosedImmersion_exists_iso_of_range_eq q R
      (equalIntersectionRanges_of_openRestrict j (affineRight K) f g V h₂)
    exact ⟨pullbackIso_of_overIsos p q L R a b ha hb⟩
  · obtain ⟨a, ha⟩ := reducedClosedImmersion_exists_iso_of_range_eq p R
      (equalIntersectionRanges_of_openRestrict i (affineRight K) f g V h₁)
    obtain ⟨b, hb⟩ := reducedClosedImmersion_exists_iso_of_range_eq q L
      (equalIntersectionRanges_of_openRestrict j (affineLeft K) f g V h₂)
    exact ⟨(pullbackIso_of_overIsos p q R L a b ha hb).trans (pullbackSymmetry R L)⟩

private theorem nodeChart_reducedIntersection {K : Type} [Field K] {X U A B : Scheme.{0}}
    [IsNoetherian U] (i : A ⟶ X) (j : B ⟶ X) [IsClosedImmersion i] [IsClosedImmersion j]
    [IsReduced A] [IsReduced B] [IsLocallyNoetherian A] [IsLocallyNoetherian B]
    (f : U ⟶ X) (g : U ⟶ NodeModel K) [Etale f] [Etale g] (x : U)
    (Z : Set X) (hZ : Z ∈ irreducibleComponents X)
    (hi : Set.range i = Z) (hj : Set.range j = otherComponentSet Z)
    (hxZ : f x ∈ Z) (hxO : f x ∈ otherComponentSet Z) :
    ∃ V : U.Opens, x ∈ V ∧ IsReduced (pullback (V.ι ≫ f) (pullback.fst i j ≫ i)) := by
  let L := pullback.fst g (affineLeft K)
  let R := pullback.fst g (affineRight K)
  obtain ⟨hL, hR⟩ := actualNode_cartesianBranchStalks_isDomain K g
  have uniqL (W : Set U) (hW : W ∈ irreducibleComponents U ∧ x ∈ W)
      (Y : Set U) (hY : Y ∈ irreducibleComponents U ∧ x ∈ Y)
      (hWL : W ⊆ g ⁻¹' Set.range (affineLeft K))
      (hYL : Y ⊆ g ⁻¹' Set.range (affineLeft K)) : W = Y := by
    apply actualBranch_component_unique L hL x W hW Y hY
    · exact (Scheme.Pullback.range_fst g (affineLeft K)).symm ▸ hWL
    · exact (Scheme.Pullback.range_fst g (affineLeft K)).symm ▸ hYL
  have uniqR (W : Set U) (hW : W ∈ irreducibleComponents U ∧ x ∈ W)
      (Y : Set U) (hY : Y ∈ irreducibleComponents U ∧ x ∈ Y)
      (hWR : W ⊆ g ⁻¹' Set.range (affineRight K))
      (hYR : Y ⊆ g ⁻¹' Set.range (affineRight K)) : W = Y := by
    apply actualBranch_component_unique R hR x W hW Y hY
    · exact (Scheme.Pullback.range_fst g (affineRight K)).symm ▸ hWR
    · exact (Scheme.Pullback.range_fst g (affineRight K)).symm ▸ hYR
  obtain ⟨hLComp, hRComp⟩ := actualNode_branchRanges_mem_irreducibleComponents K
  obtain ⟨V, hOpen, hxV, h⟩ := exists_nodalBranchSupportComparison f g x f.continuous f.isOpenMap
    g.continuous g.isOpenMap Z _ _ hZ hxZ hxO hLComp hRComp (actualNode_branchCover K) uniqL uniqR
  refine ⟨⟨V, hOpen⟩, hxV, nodeChart_reducedIntersection_ordered i j f g ⟨V, hOpen⟩ ?_⟩
  rw [hi, hj]
  exact h

/-- The actual schematic intersection of a closed reduced component
with the remaining components of an actual nodal curve is reduced. -/
theorem actualNodal_closedComponentIntersection_isReduced {K : Type} [Field K]
    {X A : Scheme.{0}} [IsNoetherian X] [IsReduced A] (q : X ⟶ Spec (CommRingCat.of K))
    (hNodal : AtWorstNodal q) (Z : Set X) (hZ : Z ∈ irreducibleComponents X)
    (i : A ⟶ X) [IsClosedImmersion i] (hi : Set.range i = Z) :
    IsReduced (pullback i (otherComponentsι Z)) := by
  let j := otherComponentsι Z
  let d := pullback.fst i j ≫ i
  let hOther := range_otherComponentsι Z
  let : IsReduced (otherComponentsSubscheme Z) :=
    vanishingIdeal_subscheme_isReduced (otherComponentsClosed Z)
  let : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian i
  let : IsLocallyNoetherian (otherComponentsSubscheme Z) :=
    LocallyOfFiniteType.isLocallyNoetherian j
  apply +allowSynthFailures @AlgebraicGeometry.isReduced_of_isReduced_stalk (pullback i j)
  intro w
  let x := d w
  have hxZ : x ∈ Z := hi ▸ Set.mem_range_self (pullback.fst i j w)
  have hxOther : x ∈ otherComponentSet Z := by
    rw [← hOther]
    exact ⟨pullback.snd i j w, (congrArg (fun m : pullback i j ⟶ X => m w)
      (pullback.condition (f := i) (g := j))).symm⟩
  have hxNonSmooth : ¬ SmoothAt q x := by
    intro hxSmooth
    let : IsDomain (X.presheaf.stalk x) := actualSmoothAt_stalk_isDomain q x hxSmooth
    obtain ⟨W, hW, hne, hxW⟩ := hxOther
    exact hne (actual_uniqueComponent_of_integralStalk x W Z hW hZ hxW hxZ)
  obtain ⟨c⟩ := (hNodal x).resolve_left hxNonSmooth
  let : Etale c.toCurve := c.curveEtale
  let : Etale c.toNode := c.nodeEtale
  obtain ⟨k, y, hy⟩ := c.U.affineCover.exists_eq c.point
  let U := c.U.affineCover.X k
  let t := c.U.affineCover.f k
  let f := t ≫ c.toCurve
  let g := t ≫ c.toNode
  let : Etale f := inferInstanceAs (Etale (t ≫ c.toCurve))
  let : Etale g := inferInstanceAs (Etale (t ≫ c.toNode))
  let : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian f
  let : CompactSpace ↥U := inferInstanceAs (CompactSpace ↥(c.U.affineCover.X k))
  let : IsNoetherian U := ⟨⟩
  have hfy : f y = x := by change c.toCurve (t y) = x; rw [hy, c.curve_point]
  obtain ⟨V, hyV, hRed⟩ := nodeChart_reducedIntersection i j f g y Z hZ hi hOther
    (hfy.symm ▸ hxZ) (hfy.symm ▸ hxOther)
  let u := V.ι ≫ f
  let : IsReduced (pullback u d) := hRed
  let y' : V.toScheme := ⟨y, hyV⟩
  have hIn : y' ∈ Set.range (pullback.fst u d) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨w, hfy.symm⟩
  obtain ⟨v, hv⟩ := hIn
  have hw : pullback.snd u d v = w := by
    have hClosed : IsClosedImmersion d := inferInstanceAs (IsClosedImmersion (pullback.fst i j ≫ i))
    apply d.isClosedEmbedding.injective
    calc
      d (pullback.snd u d v) = u (pullback.fst u d v) :=
        (congrArg (fun m : pullback u d ⟶ X => m v) (pullback.condition (f := u) (g := d))).symm
      _ = d w := (congrArg u hv).trans hfy
  exact hw ▸ WP.AlgebraicGeometry.actualReducedStalk_of_flatChart (pullback.snd u d) v

/-- The schematic intersection of the actual component and its actual
closed complement in a prestable fibre over an algebraically closed field
is the coproduct of its genuine ground-field points. -/
theorem actualNodal_closedComponentIntersection_rationalPoints_isColimit
    {K : Type} [Field K] [IsAlgClosed K] {X A : Scheme.{0}} [IsNoetherian X] [IsReduced A]
    {g : ℕ} (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q g)
    (Z : Set X) (hZ : Z ∈ irreducibleComponents X) (i : A ⟶ X) [IsClosedImmersion i]
    (hi : Set.range i = Z) :
    ∃ points : ↥(pullback i (otherComponentsι Z)) →
        (Spec (CommRingCat.of K) ⟶ pullback i (otherComponentsι Z)),
      (∀ x, points x ≫ pullback.fst i (otherComponentsι Z) ≫ i ≫ q = 𝟙 _) ∧
      Nonempty (IsColimit (Cofan.mk _ points)) := by
  let : IsReduced (pullback i (otherComponentsι Z)) :=
    actualNodal_closedComponentIntersection_isReduced q F.nodal Z hZ i hi
  exact closedComponent_intersection_rationalPoints_isColimit q F Z hZ i hi

end WP.AlgebraicGeometry.MarkedCurves
