import Papers.WP.Proof.Geometry.ActualConicComponentSpecialPoints
import Papers.WP.Proof.Geometry.Node.ZeroNormalizationMarkCompatibility
import Papers.WP.Proof.Geometry.Node.ProjectiveNodeBranchSpecialPointRigidity

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace
namespace WP.Geometry.ComponentStability
open ProjectiveNodeComponents ProjectiveLineSpecialPoints ProjectiveZeroMarkedPoints

variable (L : Type) [Field L]

/-- Counting is proved FROM distinct actual scheme-valued points, never defined by labels. -/
theorem markedSet_card_lower {X : Scheme.{0}} {n : ℕ}
    (s : Fin n → (Spec (CommRingCat.of L) ⟶ X))
    (hd : Pairwise fun i j => Disjoint (Set.range (s i)) (Set.range (s j))) :
    n ≤ (markedSet s).encard := by
  let p : Fin n → X := fun i => s i (groundPoint L)
  have hi : Function.Injective p := by
    intro i j he
    by_contra hne
    exact (Set.disjoint_left.mp (hd hne)) ⟨groundPoint L, rfl⟩
      ⟨groundPoint L, he.symm⟩
  have hr : Set.range p ⊆ markedSet s := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i, groundPoint L, rfl⟩
  have h := Set.encard_le_encard hr
  rw [hi.encard_range] at h
  simpa using h

@[reassoc] theorem component_zero_node (b : Bool) :
    specialPoint L 0 ≫ componentMorphism L b = nodeSection L := by
  change affinePoint L 0 ≫ componentMorphism L b = _
  rw [affineZero_eq_origin, NodeIntersection.projectiveOrigin_to_node]

/-- All three source morphisms map into the FULL intrinsic special subset. -/
theorem branch_special_mem (b : Bool) (i : Fin 3) (z : Spec (CommRingCat.of L)) :
    specialPoint L i z ∈ componentSpecialSet (conicMark L)
      (Set.range (componentMorphism L b)) (componentMorphism L b) := by
  change componentMorphism L b (specialPoint L i z) ∈
    markedSet (conicMark L) ∪ otherComponentSet (Set.range (componentMorphism L b))
  fin_cases i
  · right
    rw [conic_other_component_set]
    refine ⟨specialPoint L 0 z, ?_⟩
    exact (congrArg (fun a : Spec (CommRingCat.of L) ⟶ ProjectiveNode.conic L => a z)
      (component_zero_node L (!b))).trans
        (congrArg (fun a : Spec (CommRingCat.of L) ⟶ ProjectiveNode.conic L => a z)
          (component_zero_node L b)).symm
  · left
    refine ⟨movingLabel b, z, ?_⟩
    exact congrArg (fun a : Spec (CommRingCat.of L) ⟶ ProjectiveNode.conic L => a z)
      (conicMark_moving L b)
  · left
    refine ⟨infinityLabel b, z, ?_⟩
    exact congrArg (fun a : Spec (CommRingCat.of L) ⟶ ProjectiveNode.conic L => a z)
      (conicMark_infinity L b)

theorem branch_special_card (b : Bool) :
    3 ≤ (componentSpecialSet (conicMark L)
      (Set.range (componentMorphism L b)) (componentMorphism L b)).encard := by
  have h : markedSet (specialPoint L) ⊆ componentSpecialSet (conicMark L)
      (Set.range (componentMorphism L b)) (componentMorphism L b) := by
    rintro _ ⟨i, z, rfl⟩
    exact branch_special_mem L b i z
  exact (markedSet_card_lower L (specialPoint L) (specialPoints_pairwise_disjoint L)).trans
    (Set.encard_le_encard h)

/-- The ENTIRE original normalized component maps to the original closed component. -/
@[reassoc] theorem normalizationBranch_from (b : Bool) :
    ProjectiveNormalizationMarkedPoints.branchIntoNormalization L b ≫
      (ProjectiveNormalization.genericMap L).fromNormalization = componentMorphism L b := by
  rw [ProjectiveNormalizationMarkedPoints.branchIntoNormalization, Category.assoc,
    ProjectiveNormalization.normalizationIso_inv_from,
    ProjectiveNormalizationMarkedPoints.componentInjection_cover]

/-- Full actual normalization preimages of ALL marks and ALL node branches on this component. -/
def normalizationBranchSpecialSet (b : Bool) : Set (projectiveLine L) :=
  (ProjectiveNormalizationMarkedPoints.branchIntoNormalization L b) ⁻¹'
    ((ProjectiveNormalization.genericMap L).fromNormalization ⁻¹'
      (markedSet (conicMark L) ∪ otherComponentSet (Set.range (componentMorphism L b))))

/-- Whole subsets, not only the three selected point values, agree on the actual normalization. -/
theorem normalizationBranchSpecialSet_eq (b : Bool) : normalizationBranchSpecialSet L b =
    componentSpecialSet (conicMark L) (Set.range (componentMorphism L b))
      (componentMorphism L b) := by
  ext x
  change ((ProjectiveNormalizationMarkedPoints.branchIntoNormalization L b ≫
    (ProjectiveNormalization.genericMap L).fromNormalization) x ∈
      markedSet (conicMark L) ∪ otherComponentSet (Set.range (componentMorphism L b))) ↔
    componentMorphism L b x ∈
      markedSet (conicMark L) ∪ otherComponentSet (Set.range (componentMorphism L b))
  rw [normalizationBranch_from]

theorem conic_componentStable : RationalComponentStable (ProjectiveNode.structureMorphism L)
    (conicMark L) := by
  intro Z hZ
  rcases (conic_components L Z).mp hZ with rfl | rfl
  · exact ⟨componentMorphism L false, componentMorphism_isClosedImmersion L false,
      ZeroMarkedRigidity.component_ground L false, rfl, branch_special_card L false⟩
  · exact ⟨componentMorphism L true, componentMorphism_isClosedImmersion L true,
      ZeroMarkedRigidity.component_ground L true, rfl, branch_special_card L true⟩

/-- The general four-distinct-mark statement on the ACTUAL projective line. -/
theorem line_componentStable (s : Fin 4 → (Spec (CommRingCat.of L) ⟶ projectiveLine L))
    (hd : Pairwise fun i j => Disjoint (Set.range (s i)) (Set.range (s j))) :
    RationalComponentStable (NonzeroProjectiveLine.lineStructureMorphism L) s := by
  have : IrreducibleSpace (projectiveLine L) := ProjectiveLineGeometry.projectiveLine_irreducible L
  intro Z hZ
  have hZ' : Z = Set.univ := by
    simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using hZ
  subst Z
  refine ⟨𝟙 _, inferInstance, Category.id_comp _, ?_, ?_⟩
  · exact Set.range_id
  · have hm : markedSet s ⊆ componentSpecialSet s Set.univ (𝟙 (projectiveLine L)) := by
      intro x hx
      exact Or.inl hx
    exact (show (3 : ℕ∞) ≤ 4 from by decide).trans
      ((markedSet_card_lower L s hd).trans (Set.encard_le_encard hm))

variable (K : Type) [Field K] (ρ : Polynomial K →+* L)

/-- Same rho, actual zero-fibre normalization, original four labels and original ground. -/
theorem field_zero_componentStable (h0 : GeneralFieldFibre.scalarValue K L ρ = 0) :
    RationalComponentStable (GeneralFieldFibre.structureMorphism K L ρ)
      (GeneralMarkedFibre.fieldMark K L ρ) := by
  apply rationalComponentStable_transport L (GeneralFibreGlobal.zeroFibreIso K L ρ h0).symm
    (conicMark L) (GeneralMarkedFibre.fieldMark K L ρ)
    (fun i => ?_) (ProjectiveNode.structureMorphism L) _
    (GeneralFibreGlobal.zeroFibreIso_inv_ground K L ρ h0) (conic_componentStable L)
  change conicMark L i ≫ (GeneralFibreGlobal.zeroFibreIso K L ρ h0).inv = _
  rw [← GeneralMarkedFibre.fieldMark_zeroFibreIso K L ρ h0 i,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

def nonzeroLineMarks (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 0) :
    Fin 4 → (Spec (CommRingCat.of L) ⟶ projectiveLine L) :=
  fun i => GeneralMarkedFibre.fieldMark K L ρ i ≫ (GeneralFibreGlobal.nonzeroFibreIso K L ρ hc).hom

theorem nonzeroLineMarks_disjoint (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 0)
    (h1 : GeneralFieldFibre.scalarValue K L ρ ≠ 1) :
    Pairwise fun i j => Disjoint (Set.range (nonzeroLineMarks L K ρ hc i))
      (Set.range (nonzeroLineMarks L K ρ hc j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨a, rfl⟩ ⟨b, hb⟩
  have he : GeneralMarkedFibre.fieldMark K L ρ j b = GeneralMarkedFibre.fieldMark K L ρ i a :=
    (GeneralFibreGlobal.nonzeroFibreIso K L ρ hc).hom.isOpenEmbedding.injective hb
  exact (Set.disjoint_left.mp (GeneralMarkedFibre.fieldMarks_disjoint K L ρ h1 i j hij))
    ⟨a, rfl⟩ ⟨b, he⟩

theorem field_nonzero_componentStable (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 0)
    (h1 : GeneralFieldFibre.scalarValue K L ρ ≠ 1) :
    RationalComponentStable (GeneralFieldFibre.structureMorphism K L ρ)
      (GeneralMarkedFibre.fieldMark K L ρ) := by
  apply rationalComponentStable_transport L (GeneralFibreGlobal.nonzeroFibreIso K L ρ hc).symm
    (nonzeroLineMarks L K ρ hc) (GeneralMarkedFibre.fieldMark K L ρ)
    (fun i => ?_) (NonzeroProjectiveLine.lineStructureMorphism L) _
    (GeneralFibreGlobal.nonzeroFibreIso_inv_ground K L ρ hc)
    (line_componentStable L _ (nonzeroLineMarks_disjoint L K ρ hc h1))
  change (GeneralMarkedFibre.fieldMark K L ρ i ≫
    (GeneralFibreGlobal.nonzeroFibreIso K L ρ hc).hom) ≫
      (GeneralFibreGlobal.nonzeroFibreIso K L ρ hc).inv = _
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem field_componentStable (h1 : GeneralFieldFibre.scalarValue K L ρ ≠ 1) :
    RationalComponentStable (GeneralFieldFibre.structureMorphism K L ρ)
      (GeneralMarkedFibre.fieldMark K L ρ) := by
  by_cases h0 : GeneralFieldFibre.scalarValue K L ρ = 0
  · exact field_zero_componentStable L K ρ h0
  · exact field_nonzero_componentStable L K ρ h0 h1

end WP.Geometry.ComponentStability
