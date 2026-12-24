import Papers.WP.Proof.Local.BorderedSource.TotalFaces
import Papers.WP.Proof.Local.TupleIntegral.PolishAndCap

/-! The original representation function space and its faithful discrete
locus in the actual evaluation topology. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory TopologicalSpace Topology
open scoped MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN

variable (R : CofiniteSurfaceGroup)

private def evaluationMap (rho : Representation R) : Deck R.val → PSL2 := rho.hom

theorem continuous_representation_evaluation (b : Deck R.val) :
    Continuous (fun rho : Representation R => rho.hom b) :=
  (continuous_apply b).comp continuous_induced_dom

private theorem representation_evaluation_closed :
    IsClosed (range (evaluationMap R)) := by
  have hEq : range (evaluationMap R) =
      {f | f 1 = 1} ∩ ⋂ a : Deck R.val, ⋂ b : Deck R.val, {f | f (a * b) = f a * f b} := by
    ext f
    constructor
    · rintro ⟨rho, rfl⟩
      exact ⟨rho.hom.map_one, mem_iInter.mpr (fun a =>
        mem_iInter.mpr (fun b => rho.hom.map_mul a b))⟩
    · rintro ⟨h₁, hm⟩
      refine ⟨⟨{ toFun := f, map_one' := h₁, map_mul' := ?_ }⟩, rfl⟩
      intro a b
      exact mem_iInter.mp (mem_iInter.mp hm a) b
  rw [hEq]
  exact (isClosed_eq (continuous_apply 1) continuous_const).inter
    (isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply (a * b)) ((continuous_apply a).mul (continuous_apply b)))

/-- The actual reference homomorphisms are a Polish space in their
existing evaluation topology. -/
theorem representation_polishSpace : PolishSpace (Representation R) := by
  let : PolishSpace PSL2 := TupleIntegral.psl_polish
  let : Countable (Deck R.val) := inferInstance
  have hEmb : IsEmbedding (evaluationMap R) := by
    refine ⟨⟨rfl⟩, ?_⟩
    intro r s h
    cases r with
    | mk r =>
      cases s with
      | mk s =>
        congr 1
        apply MonoidHom.ext
        exact congrFun h
  exact (IsClosedEmbedding.mk hEmb (representation_evaluation_closed R)).polishSpace

/-- Faithfulness of the original homomorphism is Borel in the exact
reference representation space. -/
theorem measurableSet_faithful_representation :
    MeasurableSet {rho : Representation R | Function.Injective rho.hom} := by
  have hEq : {rho : Representation R | Function.Injective rho.hom} =
      ⋂ a : Deck R.val, ⋂ b : Deck R.val, {rho : Representation R | rho.hom a = rho.hom b → a = b} := by
    ext rho
    simp only [mem_ofPred_eq, mem_iInter, Function.Injective]
  rw [hEq]
  apply MeasurableSet.iInter
  intro a
  apply MeasurableSet.iInter
  intro b
  by_cases h : a = b
  · simp [h]
  · simp only [h, imp_false]
    change MeasurableSet {rho : Representation R | rho.hom a = rho.hom b}ᶜ
    exact (isClosed_eq (continuous_representation_evaluation R a)
      (continuous_representation_evaluation R b)).measurableSet.compl

private theorem discrete_range_iff_has_basis_neighborhood (rho : Representation R) :
    DiscreteTopology rho.hom.range ↔ ∃ U : TopologicalSpace.countableBasis PSL2,
      (1 : PSL2) ∈ U.val ∧ ∀ b : Deck R.val, rho.hom b ∈ U.val → rho.hom b = 1 := by
  constructor
  · intro hd
    obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.mp (isOpen_discrete ({1} : Set rho.hom.range))
    have h₁ : (1 : PSL2) ∈ U := by
      have h : (1 : rho.hom.range) ∈ Subtype.val ⁻¹' U := by rw [hpre]; simp
      exact h
    obtain ⟨V, hV, h1V, hVU⟩ :=
      (TopologicalSpace.isBasis_countableBasis PSL2).exists_subset_of_mem_open h₁ hU
    refine ⟨⟨V, hV⟩, h1V, ?_⟩
    intro b hb
    have hb' : (⟨rho.hom b, ⟨b, rfl⟩⟩ : rho.hom.range) ∈ Subtype.val ⁻¹' U := hVU hb
    rw [hpre] at hb'
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp hb')
  · rintro ⟨U, hU₁, hU⟩
    apply discreteTopology_of_isOpen_singleton_one
    have hEq : ({1} : Set rho.hom.range) = Subtype.val ⁻¹' U.val := by
      ext b
      constructor
      · rintro hb
        simpa only [Set.mem_preimage, Set.mem_singleton_iff.mp hb, Subgroup.coe_one] using hU₁
      · rcases b with ⟨b, ⟨a, rfl⟩⟩
        intro ha
        exact Set.mem_singleton_iff.mpr (Subtype.ext (hU a ha))
    rw [hEq]
    exact (TopologicalSpace.isOpen_of_mem_countableBasis U.property).preimage continuous_subtype_val

/-- Discreteness of the actual image is a Borel condition on the original
representations, using countable deck words and an actual identity neighborhood. -/
theorem measurableSet_discrete_representation_image :
    MeasurableSet {rho : Representation R | DiscreteTopology rho.hom.range} := by
  have hEq : {rho : Representation R | DiscreteTopology rho.hom.range} =
      ⋃ U : TopologicalSpace.countableBasis PSL2,
        {rho | (1 : PSL2) ∈ U.val} ∩
          ⋂ b : Deck R.val, {rho : Representation R | rho.hom b ∈ U.val → rho.hom b = 1} := by
    ext rho
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter,
      discrete_range_iff_has_basis_neighborhood]
  rw [hEq]
  apply MeasurableSet.iUnion
  intro U
  apply (MeasurableSet.const _).inter
  apply MeasurableSet.iInter
  intro b
  have hSet : {rho : Representation R | rho.hom b ∈ U.val → rho.hom b = 1} =
      (fun rho : Representation R => rho.hom b) ⁻¹' (U.valᶜ ∪ {1}) := by
    ext rho
    simp only [mem_ofPred_eq, mem_preimage, mem_union, mem_compl_iff, mem_singleton_iff]
    tauto
  rw [hSet]
  exact (continuous_representation_evaluation R b).measurable
    (((TopologicalSpace.isOpen_of_mem_countableBasis U.property).measurableSet.compl).union
      (measurableSet_singleton 1))

#print axioms representation_polishSpace
#print axioms measurableSet_faithful_representation
#print axioms measurableSet_discrete_representation_image

end WP.V5.Local.BorderedSource
