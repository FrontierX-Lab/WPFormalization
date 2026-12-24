import Papers.WP.Proof.Geometry.Node.ReducedClosedComponentFactor
import Papers.WP.Proof.Geometry.Node.MarkedFibreThreePointConsumers

/-! The original infinity labels force a genuine automorphism of the conic
to preserve each actual closed P¹. Reduced-source pullbacks then give
scheme lifts and genuine inverse branch isomorphisms. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ZeroMarkedRigidity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ProjectiveNodeComponents ProjectiveLineSpecialPoints ProjectiveZeroMarkedPoints
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
variable (K : Type*) [Field K]

theorem infinity_not_other (b : Bool) (z : Spec (CommRingCat.of K)) :
    (infinityPoint K ≫ componentMorphism K b) z ∉ Set.range (componentMorphism K (!b)) := by
  intro h
  have hp : (infinityPoint K ≫ componentMorphism K b) z ∈
      Set.range (componentMorphism K false) ∩ Set.range (componentMorphism K true) := by
    have hb : (infinityPoint K ≫ componentMorphism K b) z ∈ Set.range (componentMorphism K b) :=
      ⟨infinityPoint K z, rfl⟩
    cases b
    · exact ⟨hb, h⟩
    · exact ⟨h, hb⟩
  have hz := intersection_subset_zChart K hp
  change z ∈ (infinityPoint K ≫ componentMorphism K b) ⁻¹ᵁ ProjectiveNode.zChart K at hz
  erw [Scheme.Hom.comp_preimage, NodeIntersection.component_preimage_z,
    infinityPoint_preimage_z] at hz
  exact hz

theorem component_range_preserved (e : ProjectiveNode.conic K ≅ ProjectiveNode.conic K)
    (hinf : ∀ b : Bool, conicMark K (infinityLabel b) ≫ e.hom = conicMark K (infinityLabel b))
    (b : Bool) : Set.range (componentMorphism K b ≫ e.hom) ⊆ Set.range (componentMorphism K b) := by
  let : IrreducibleSpace (projectiveLine K) := ProjectiveLineGeometry.projectiveLine_irreducible K
  let : IsClosedImmersion (componentMorphism K false) := componentMorphism_isClosedImmersion K false
  let : IsClosedImmersion (componentMorphism K true) := componentMorphism_isClosedImmersion K true
  have hi : IsPreirreducible (Set.range (componentMorphism K b ≫ e.hom)) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (projectiveLine K)).isPreirreducible.image
        (componentMorphism K b ≫ e.hom) (componentMorphism K b ≫ e.hom).continuous.continuousOn
  have hc : Set.range (componentMorphism K b ≫ e.hom) ⊆
      Set.range (componentMorphism K false) ∪ Set.range (componentMorphism K true) := by
    rw [componentMorphism_cover]
    exact Set.subset_univ _
  have hd := (isPreirreducible_iff_isClosed_union_isClosed.mp hi)
    _ _ (componentMorphism K false).isClosedEmbedding.isClosed_range
      (componentMorphism K true).isClosedEmbedding.isClosed_range hc
  have hn : ¬ Set.range (componentMorphism K b ≫ e.hom) ⊆ Set.range (componentMorphism K (!b)) := by
    intro H
    let z : Spec (CommRingCat.of K) := Classical.choice inferInstance
    have he := hinf b
    rw [conicMark_infinity] at he
    have hz := congrArg (fun f : Spec (CommRingCat.of K) ⟶ ProjectiveNode.conic K => f z) he
    exact infinity_not_other K b z (hz ▸ H ⟨infinityPoint K z, rfl⟩)
  cases b
  · exact hd.resolve_right hn
  · exact hd.resolve_left hn

theorem inverse_fixes_infinity (e : ProjectiveNode.conic K ≅ ProjectiveNode.conic K)
    (hinf : ∀ b : Bool, conicMark K (infinityLabel b) ≫ e.hom = conicMark K (infinityLabel b)) :
    ∀ b : Bool, conicMark K (infinityLabel b) ≫ e.inv = conicMark K (infinityLabel b) := by
  intro b
  have h := congrArg (fun f : Spec (CommRingCat.of K) ⟶ ProjectiveNode.conic K => f ≫ e.inv) (hinf b)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h.symm

def branchMap (e : ProjectiveNode.conic K ≅ ProjectiveNode.conic K)
    (hinf : ∀ b : Bool, conicMark K (infinityLabel b) ≫ e.hom = conicMark K (infinityLabel b))
    (b : Bool) : projectiveLine K ⟶ projectiveLine K := by
  let : IsReduced (projectiveLine K) := ProjectiveLineGeometry.projectiveLine_reduced K
  let : IsClosedImmersion (componentMorphism K b) := componentMorphism_isClosedImmersion K b
  exact ReducedClosedFactor.lift (componentMorphism K b) (componentMorphism K b ≫ e.hom)
    (component_range_preserved K e hinf b)

@[reassoc] theorem branchMap_fac (e : ProjectiveNode.conic K ≅ ProjectiveNode.conic K)
    (hinf : ∀ b : Bool, conicMark K (infinityLabel b) ≫ e.hom = conicMark K (infinityLabel b))
    (b : Bool) : branchMap K e hinf b ≫ componentMorphism K b = componentMorphism K b ≫ e.hom := by
  let : IsReduced (projectiveLine K) := ProjectiveLineGeometry.projectiveLine_reduced K
  let : IsClosedImmersion (componentMorphism K b) := componentMorphism_isClosedImmersion K b
  exact ReducedClosedFactor.lift_fac (componentMorphism K b) (componentMorphism K b ≫ e.hom)
    (component_range_preserved K e hinf b)

def branchIso (e : ProjectiveNode.conic K ≅ ProjectiveNode.conic K)
    (hinf : ∀ b : Bool, conicMark K (infinityLabel b) ≫ e.hom = conicMark K (infinityLabel b))
    (b : Bool) : projectiveLine K ≅ projectiveLine K where
  hom := branchMap K e hinf b
  inv := branchMap K e.symm (inverse_fixes_infinity K e hinf) b
  hom_inv_id := by
    let : IsClosedImmersion (componentMorphism K b) := componentMorphism_isClosedImmersion K b
    apply (cancel_mono (componentMorphism K b)).mp
    rw [Category.assoc, branchMap_fac, branchMap_fac_assoc]
    simp
  inv_hom_id := by
    let : IsClosedImmersion (componentMorphism K b) := componentMorphism_isClosedImmersion K b
    apply (cancel_mono (componentMorphism K b)).mp
    rw [Category.assoc, branchMap_fac, branchMap_fac_assoc]
    simp

@[reassoc] theorem branchIso_hom_fac (e : ProjectiveNode.conic K ≅ ProjectiveNode.conic K)
    (hinf : ∀ b : Bool, conicMark K (infinityLabel b) ≫ e.hom = conicMark K (infinityLabel b))
    (b : Bool) : (branchIso K e hinf b).hom ≫ componentMorphism K b =
      componentMorphism K b ≫ e.hom := branchMap_fac K e hinf b

@[reassoc] theorem branchIso_inv_fac (e : ProjectiveNode.conic K ≅ ProjectiveNode.conic K)
    (hinf : ∀ b : Bool, conicMark K (infinityLabel b) ≫ e.hom = conicMark K (infinityLabel b))
    (b : Bool) : (branchIso K e hinf b).inv ≫ componentMorphism K b =
      componentMorphism K b ≫ e.inv := branchMap_fac K e.symm (inverse_fixes_infinity K e hinf) b
end WP.Geometry.ZeroMarkedRigidity
