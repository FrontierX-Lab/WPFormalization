import Mathlib.Topology.Bases
import Mathlib.Topology.Maps.Basic

noncomputable section
namespace WP.Probability
open Set TopologicalSpace Topology
open scoped Topology

/-- A second-countable initial topology needs only countably many of its coordinates. -/
theorem exists_countable_isInducing_coordinates
    {X I Y : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] (q : X → I → Y) (hq : IsInducing q) :
    ∃ J : Set I, J.Countable ∧ IsInducing (fun x (i : J) => q x i.val) := by
  classical
  obtain ⟨S, hSsub, hSc, hS⟩ :=
    (hq.isTopologicalBasis (isTopologicalBasis_pi
      (fun _ : I => isTopologicalBasis_opens))).exists_countable
  have hr (s : S) : ∃ (U : I → Set Y) (F : Finset I),
      (∀ i ∈ F, IsOpen (U i)) ∧ s.val = q ⁻¹' Set.pi (F : Set I) U := by
    obtain ⟨t, ⟨U, F, hU, rfl⟩, he⟩ := hSsub s.property
    exact ⟨U, F, hU, he.symm⟩
  choose U F hU he using hr
  let J : Set I := ⋃ s : S, (F s : Set I)
  let : Countable S := hSc.to_subtype
  have hJ : J.Countable := Set.countable_iUnion fun s => (F s).finite_toSet.countable
  have hF (s : S) {i : I} (hi : i ∈ F s) : i ∈ J := mem_iUnion.mpr ⟨s, hi⟩
  let qr : X → J → Y := fun x i => q x i.val
  have hc : Continuous qr := continuous_pi fun i => (continuous_apply i.val).comp hq.continuous
  refine ⟨J, hJ, ⟨le_antisymm hc.le_induced ?_⟩⟩
  rw [hS.eq_generateFrom]
  apply le_generateFrom_iff_subset_isOpen.mpr
  intro s hs
  let V : Set (J → Y) := ⋂ i : (F ⟨s, hs⟩),
    (fun p : J → Y => p ⟨i.val, hF ⟨s, hs⟩ i.property⟩) ⁻¹' U ⟨s, hs⟩ i.val
  have hV : IsOpen V := isOpen_iInter_of_finite fun i =>
    (hU ⟨s, hs⟩ i.val i.property).preimage (continuous_apply _)
  change IsOpen[TopologicalSpace.induced qr inferInstance] s
  rw [isOpen_induced_iff]
  refine ⟨V, hV, ?_⟩
  have he' : s = q ⁻¹' Set.pi (F ⟨s, hs⟩ : Set I) (U ⟨s, hs⟩) := he ⟨s, hs⟩
  rw [he']
  ext x
  simp only [V, qr, mem_preimage, mem_iInter, Set.mem_pi]
  constructor
  · intro h i hi
    exact h ⟨i, hi⟩
  · intro h i
    exact h i.val i.property

end WP.Probability
