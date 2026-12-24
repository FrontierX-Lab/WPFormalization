import Papers.WP.Proof.AlgebraicGeometry.ActualNodalClosedIntersection
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothAtEtaleDescent

/-! The closed complement of a component meets the correct branch in an étale node chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open WP.Geometry.NodeIntersection WP.Geometry.NodeBranchFinite

local notation:max "pt " R:max => Spec (CommRingCat.of R)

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

variable {K : Type} [Field K] {X Z U : Scheme.{0}}

theorem split_at_branch [IsNoetherian U] (i : X ⟶ Z)
    (f : U ⟶ Z) (g : U ⟶ NodeModel K) [Etale f] [Etale g] (x : U)
    (T : Set Z) (hT : T ∈ irreducibleComponents Z) (hi : Set.range i = otherComponentSet T)
    (hxT : f x ∈ T) (hxO : f x ∈ otherComponentSet T) :
    ∃ (V : U.Opens) (a : pt (Polynomial K) ⟶ NodeModel K), x ∈ V ∧
      (a = affineLeft K ∨ a = affineRight K) ∧
      Set.range (pullback.fst (V.ι ≫ f) i) = Set.range (pullback.fst (V.ι ≫ g) a) := by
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
    g.continuous g.isOpenMap T _ _ hT hxT hxO hLComp hRComp (actualNode_branchCover K) uniqL uniqR
  rcases h with h|h
  · refine ⟨⟨V,hOpen⟩,affineRight K,hxV,Or.inr rfl,
      equalIntersectionRanges_of_openRestrict i _ f g _ ?_⟩
    rw [hi]; exact h.2
  · refine ⟨⟨V,hOpen⟩,affineLeft K,hxV,Or.inl rfl,
      equalIntersectionRanges_of_openRestrict i _ f g _ ?_⟩
    rw [hi]; exact h.2

theorem branch_smooth (a : pt (Polynomial K) ⟶ NodeModel K)
    (ha : a = affineLeft K ∨ a = affineRight K) :
    SmoothOfRelativeDimension 1 (a ≫ nodeGround K) := by
  have he : a ≫ nodeGround K = Spec.algebraMap K (Polynomial K) := by
    rcases ha with rfl|rfl
    · rw [affineLeft,nodeGround,← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c =>
        congrArg Prod.fst ((branchInclusion K).commutes c)))
    · rw [affineRight,nodeGround,← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c =>
        congrArg Prod.snd ((branchInclusion K).commutes c)))
  rw [he]
  have h : Algebra.IsStandardSmoothOfRelativeDimension 1 K (Polynomial K) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
      (MvPolynomial.uniqueAlgEquiv K (Fin 1))
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mpr
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr h)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach
