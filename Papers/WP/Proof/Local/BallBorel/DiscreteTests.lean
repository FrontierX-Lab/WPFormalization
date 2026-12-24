import Papers.WP.Proof.Local.BallBorel.TorsionTests
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Bases

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Topology
open scoped BigOperators ENNReal Classical
universe u
namespace WP.V5.Local.BallBorel
open WP.V5.Local.Factorial
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem generatedDiscrete_iff_open (q : Configuration G) :
    DiscreteTopology (generatedGroup q) ↔
      ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ ¬generatedHits q (U \ {1}) := by
  constructor
  · intro hd
    let := hd
    have ho : IsOpen ({1} : Set (generatedGroup q)) := isOpen_discrete _
    obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp ho
    have h1 : (1 : G) ∈ U := by
      have h : (1 : generatedGroup q) ∈ (Subtype.val ⁻¹' U) := by rw [he]; simp
      exact h
    refine ⟨U, hU, h1, ?_⟩
    rintro ⟨g, hg, hU', hn⟩
    have hpre : (⟨g, hg⟩ : generatedGroup q) ∈ (Subtype.val ⁻¹' U) := hU'
    rw [he] at hpre
    have hg1 : g = 1 := congrArg Subtype.val (Set.mem_singleton_iff.mp hpre)
    exact hn (by simp [hg1])
  · rintro ⟨U, hU, h1, hn⟩
    apply discreteTopology_of_isOpen_singleton_one
    have he : ({1} : Set (generatedGroup q)) = Subtype.val ⁻¹' U := by
      ext g
      constructor
      · intro h
        have hg : g = 1 := Set.mem_singleton_iff.mp h
        simpa only [hg, Set.mem_preimage, Subgroup.coe_one] using h1
      · intro h
        by_contra hne
        apply hn
        refine ⟨g.val, g.property, h, ?_⟩
        intro hval
        exact hne (Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp hval)))
    rw [he]
    exact hU.preimage continuous_subtype_val

variable [SecondCountableTopology G]

theorem generatedDiscrete_iff_basis (q : Configuration G) :
    DiscreteTopology (generatedGroup q) ↔
      ∃ U : TopologicalSpace.countableBasis G,
        (1 : G) ∈ U.val ∧ ¬generatedHits q (U.val \ {1}) := by
  rw [generatedDiscrete_iff_open]
  constructor
  · rintro ⟨U, hU, h1, hn⟩
    obtain ⟨V, hV, h1V, hVU⟩ :=
      (TopologicalSpace.isBasis_countableBasis G).exists_subset_of_mem_open h1 hU
    refine ⟨⟨V, hV⟩, h1V, ?_⟩
    rintro ⟨g, hg, hV', hne⟩
    exact hn ⟨g, hg, hVU hV', hne⟩
  · rintro ⟨U, h1, hn⟩
    exact ⟨U.val, TopologicalSpace.isOpen_of_mem_countableBasis U.property, h1, hn⟩

variable [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G]
  [MeasurableInv G] [MeasurableSingletonClass G]

theorem measurableSet_generatedDiscrete :
    MeasurableSet {q : Configuration G | DiscreteTopology (generatedGroup q)} := by
  have he : {q : Configuration G | DiscreteTopology (generatedGroup q)} =
      ⋃ U : TopologicalSpace.countableBasis G,
        {q | (1 : G) ∈ U.val ∧ ¬generatedHits q (U.val \ {1})} := by
    ext q
    simp only [Set.mem_ofPred_eq, generatedDiscrete_iff_basis, Set.mem_iUnion]
  rw [he]
  apply MeasurableSet.iUnion
  intro U
  by_cases h1 : (1 : G) ∈ U.val
  · simp only [h1, true_and]
    exact (measurableSet_generatedHits _
      ((TopologicalSpace.isOpen_of_mem_countableBasis U.property).measurableSet.diff
        (measurableSet_singleton 1))).compl
  · simp [h1]

def ValidGenerated (q : Configuration G) : Prop :=
  DiscreteTopology (generatedGroup q) ∧ GeneratedTorsionFree q

theorem measurableSet_validGenerated :
    MeasurableSet {q : Configuration G | ValidGenerated q} :=
  measurableSet_generatedDiscrete.inter measurableSet_generatedTorsionFree

end WP.V5.Local.BallBorel
