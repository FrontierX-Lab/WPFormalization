import Papers.WP.Proof.Geometry.Node.ProjectiveNodeMarkedComponentLifts
import Papers.WP.Proof.Geometry.Node.ProjectiveNormalizationMarkedPoints
import Mathlib.Data.Set.Card

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set
namespace WP.Geometry.ComponentStability
open ProjectiveNodeComponents ProjectiveLineSpecialPoints ProjectiveZeroMarkedPoints

/-- A ground-field point is fixed independently of any labels or component enumeration. -/
def groundPoint (L : Type) [Field L] : Spec (CommRingCat.of L) :=
  ⟨⊥, inferInstance⟩

variable {X : Scheme.{0}} {n : ℕ}

/-- All actual original marked images, not a chosen finite list on a component. -/
def markedSet {L : Type} [Field L] (marks : Fin n → (Spec (CommRingCat.of L) ⟶ X)) : Set X :=
  {x | ∃ i, x ∈ Set.range (marks i)}

/-- The other ACTUAL irreducible components determine the node branches of a smooth component. -/
def otherComponentSet (Z : Set X) : Set X :=
  {x | ∃ W ∈ irreducibleComponents X, W ≠ Z ∧ x ∈ W}

/-- Full marked preimages plus all node branches, on an actual component map.
For the smooth rational components below this is their full normalization special subset. -/
def componentSpecialSet {L : Type} [Field L]
    (marks : Fin n → (Spec (CommRingCat.of L) ⟶ X)) (Z : Set X)
    (j : projectiveLine L ⟶ X) : Set (projectiveLine L) :=
  j ⁻¹' (markedSet marks ∪ otherComponentSet Z)

/-- Standard genus-zero component criterion: EVERY actual component is a genuine
L-rational smooth normalization component with at least three distinct special points.
No ampleness/dualizing or moduli-functor characterization is asserted. -/
def RationalComponentStable {L : Type} [Field L] (q : X ⟶ Spec (CommRingCat.of L))
    (marks : Fin n → (Spec (CommRingCat.of L) ⟶ X)) : Prop :=
  ∀ Z ∈ irreducibleComponents X, ∃ j : projectiveLine L ⟶ X,
    IsClosedImmersion j ∧ j ≫ q = NonzeroProjectiveLine.lineStructureMorphism L ∧
      Set.range j = Z ∧ 3 ≤ (componentSpecialSet marks Z j).encard

private theorem components_pair {A B : Set X} (hAc : IsClosed A) (hBc : IsClosed B)
    (hAi : IsIrreducible A) (hBi : IsIrreducible B) (hcov : A ∪ B = Set.univ)
    (hAB : ¬ A ⊆ B) (hBA : ¬ B ⊆ A) (Z : Set X) :
    Z ∈ irreducibleComponents X ↔ Z = A ∨ Z = B := by
  have hin (W : Set X) (hW : IsIrreducible W) : W ⊆ A ∨ W ⊆ B :=
    isPreirreducible_iff_isClosed_union_isClosed.mp hW.2 A B hAc hBc
      (by rw [hcov]; exact Set.subset_univ _)
  have hAm : A ∈ irreducibleComponents X := by
    refine ⟨hAi, ?_⟩
    intro W hWi hAW
    rcases hin W hWi with hWA | hWB
    · exact hWA
    · exact (hAB (hAW.trans hWB)).elim
  have hBm : B ∈ irreducibleComponents X := by
    refine ⟨hBi, ?_⟩
    intro W hWi hBW
    rcases hin W hWi with hWA | hWB
    · exact (hBA (hBW.trans hWA)).elim
    · exact hWB
  constructor
  · intro hZ
    rcases hin Z hZ.1 with hZA | hZB
    · exact Or.inl (Set.Subset.antisymm hZA (hZ.2 hAi hZA))
    · exact Or.inr (Set.Subset.antisymm hZB (hZ.2 hBi hZB))
  · rintro (rfl | rfl)
    · exact hAm
    · exact hBm

variable (L : Type) [Field L]

theorem branch_range_irreducible (b : Bool) :
    IsIrreducible (Set.range (componentMorphism L b)) := by
  have : IrreducibleSpace (projectiveLine L) := ProjectiveLineGeometry.projectiveLine_irreducible L
  simpa only [Set.image_univ] using
    (IrreducibleSpace.isIrreducible_univ (projectiveLine L)).image
      (componentMorphism L b) (componentMorphism L b).continuous.continuousOn

theorem branch_range_closed (b : Bool) : IsClosed (Set.range (componentMorphism L b)) := by
  have := componentMorphism_isClosedImmersion L b
  exact (componentMorphism L b).isClosedEmbedding.isClosed_range

theorem branch_not_subset_other (b : Bool) :
    ¬ Set.range (componentMorphism L b) ⊆ Set.range (componentMorphism L (!b)) := by
  intro h
  exact ZeroMarkedRigidity.infinity_not_other L b (groundPoint L)
    (h ⟨infinityPoint L (groundPoint L), rfl⟩)

/-- The original two CLOSED scheme images are precisely ALL irreducible components. -/
theorem conic_components (Z : Set (ProjectiveNode.conic L)) :
    Z ∈ irreducibleComponents (ProjectiveNode.conic L) ↔
      Z = Set.range (componentMorphism L false) ∨ Z = Set.range (componentMorphism L true) :=
  components_pair (branch_range_closed L false) (branch_range_closed L true)
    (branch_range_irreducible L false) (branch_range_irreducible L true)
    (componentMorphism_cover L) (branch_not_subset_other L false)
    (branch_not_subset_other L true) Z

theorem branch_is_component (b : Bool) :
    Set.range (componentMorphism L b) ∈ irreducibleComponents (ProjectiveNode.conic L) := by
  rw [conic_components]
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem branch_ranges_ne (b : Bool) :
    Set.range (componentMorphism L (!b)) ≠ Set.range (componentMorphism L b) := by
  intro h
  exact branch_not_subset_other L b (by rw [h])

/-- The intrinsic OTHER-component set is proved equal to the other original image,
not defined by the Bool branch enumeration. -/
theorem conic_other_component_set (b : Bool) :
    otherComponentSet (Set.range (componentMorphism L b)) =
      Set.range (componentMorphism L (!b)) := by
  ext x
  constructor
  · rintro ⟨W, hW, hne, hx⟩
    rcases (conic_components L W).mp hW with rfl | rfl
    · cases b
      · exact (hne rfl).elim
      · exact hx
    · cases b
      · exact hx
      · exact (hne rfl).elim
  · intro hx
    exact ⟨_, branch_is_component L (!b), branch_ranges_ne L b, hx⟩



variable {X Y : Scheme.{0}} (e : X ≅ Y)

theorem schemeIso_surjective : Function.Surjective (e.hom : X → Y) :=
  e.hom.homeomorph.surjective

theorem component_image {Z : Set X} (hZ : Z ∈ irreducibleComponents X) :
    e.hom '' Z ∈ irreducibleComponents Y :=
  image_mem_irreducibleComponents_of_isPreirreducible_fiber e.hom e.hom.continuous
    e.hom.isOpenEmbedding.isOpenMap
    (fun _ => (Set.subsingleton_singleton.preimage
      e.hom.isOpenEmbedding.injective).isPreirreducible)
    (schemeIso_surjective e) hZ

theorem component_preimage {Z : Set Y} (hZ : Z ∈ irreducibleComponents Y) :
    e.hom ⁻¹' Z ∈ irreducibleComponents X :=
  preimage_mem_irreducibleComponents hZ e.hom.isOpenEmbedding
    (by
      obtain ⟨z, hz⟩ := hZ.1.nonempty
      obtain ⟨x, hx⟩ := schemeIso_surjective e z
      exact ⟨z, hz, ⟨x, hx⟩⟩)

/-- Whole intrinsic node-branch subsets are transported, including every other component. -/
theorem otherComponentSet_transport (Z : Set Y) :
    otherComponentSet (e.hom ⁻¹' Z) = e.hom ⁻¹' otherComponentSet Z := by
  ext x
  constructor
  · rintro ⟨W, hW, hne, hx⟩
    refine ⟨e.hom '' W, component_image e hW, ?_, ⟨x, hx, rfl⟩⟩
    intro he
    apply hne
    have h := congrArg (fun U : Set Y => e.hom ⁻¹' U) he
    simpa only [Set.preimage_image_eq _ e.hom.isOpenEmbedding.injective] using h
  · rintro ⟨W, hW, hne, hx⟩
    refine ⟨e.hom ⁻¹' W, component_preimage e hW, ?_, hx⟩
    intro he
    apply hne
    have h := congrArg (fun U : Set X => e.hom '' U) he
    simpa only [Set.image_preimage_eq _ (schemeIso_surjective e)] using h

variable {n : ℕ} (s : Fin n → (Spec (CommRingCat.of L) ⟶ X))
    (t : Fin n → (Spec (CommRingCat.of L) ⟶ Y)) (hm : ∀ i, s i ≫ e.hom = t i)

include hm in
theorem markedSet_transport : e.hom ⁻¹' markedSet t = markedSet s := by
  ext x
  constructor
  · rintro ⟨i, z, hz⟩
    refine ⟨i, z, ?_⟩
    apply e.hom.isOpenEmbedding.injective
    exact (congrArg (fun a : Spec (CommRingCat.of L) ⟶ Y => a z) (hm i)).trans hz
  · rintro ⟨i, z, hz⟩
    refine ⟨i, z, ?_⟩
    exact (congrArg (fun a : Spec (CommRingCat.of L) ⟶ Y => a z) (hm i)).symm.trans
      (congrArg e.hom hz)

include hm in
theorem componentSpecialSet_transport (Z : Set Y) (j : projectiveLine L ⟶ X) :
    componentSpecialSet t Z (j ≫ e.hom) =
      componentSpecialSet s (e.hom ⁻¹' Z) j := by
  change j ⁻¹' (e.hom ⁻¹' (markedSet t ∪ otherComponentSet Z)) = _
  rw [Set.preimage_union, markedSet_transport L e s t hm,
    ← otherComponentSet_transport]
  rfl

variable (q : X ⟶ Spec (CommRingCat.of L)) (r : Y ⟶ Spec (CommRingCat.of L))
    (he : e.hom ≫ r = q)

include hm he in
theorem rationalComponentStable_transport (h : RationalComponentStable q s) :
    RationalComponentStable r t := by
  intro Z hZ
  obtain ⟨j, hj, hground, hrange, hcard⟩ := h _ (component_preimage e hZ)
  refine ⟨j ≫ e.hom, ?_, ?_, ?_, ?_⟩
  · have := hj; infer_instance
  · rw [Category.assoc, he]; exact hground
  · change Set.range (e.hom ∘ j) = Z
    rw [Set.range_comp, hrange, Set.image_preimage_eq _ (schemeIso_surjective e)]
  · rw [componentSpecialSet_transport L e s t hm]
    exact hcard

end WP.Geometry.ComponentStability
