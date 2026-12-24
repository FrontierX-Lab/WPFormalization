import Papers.WP.Proof.Geometry.ActualSupportFilling.CollarGluing
import Mathlib.Topology.Connected.Clopen

/-! OWN assembly of WHOLE components from a finite actual closed partition.
The application must still prove the literal range/coverage/disjointness
facts; these are not supplied by a new source record. -/
noncomputable section
universe u v w
namespace WP.V5.Stage1.SupportFilling
open Set Topology

/-- Finite actual closed pieces that cover, are pairwise disjoint and are
connected are exactly the original whole connected components. -/
theorem component_eq_of_finite_closed_partition
    {X : Type u} [TopologicalSpace X] {ι : Type v} [Finite ι]
    (A : ι → Set X) (hclosed : ∀ i, IsClosed (A i))
    (hconn : ∀ i, IsPreconnected (A i))
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hcover : ⋃ i, A i = univ) (i : ι) {x : X} (hx : x ∈ A i) :
    connectedComponent x = A i := by
  have hcompl : (A i)ᶜ = ⋃ j : {j : ι // j ≠ i}, A j.val := by
    ext p
    constructor
    · intro hp
      have hc : p ∈ ⋃ j, A j := hcover.symm ▸ mem_univ p
      obtain ⟨j, hj⟩ := mem_iUnion.mp hc
      have hji : j ≠ i := by intro he; exact hp (he ▸ hj)
      exact mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩
    · intro hp
      obtain ⟨j, hj⟩ := mem_iUnion.mp hp
      intro hi
      exact Set.disjoint_left.mp (hdisjoint j.val i j.property) hj hi
  have hcc : IsClosed (A i)ᶜ := by
    rw [hcompl]
    exact isClosed_iUnion_of_finite (fun j => hclosed j.val)
  have hclopen : IsClopen (A i) := ⟨hclosed i, by simpa only [compl_compl] using hcc.isOpen_compl⟩
  exact subset_antisymm (hclopen.connectedComponent_subset hx)
    ((hconn i).subset_connectedComponent hx)

/-- Whole-component assembly for actual glued collars. A connected collar
base and genuine closed embeddings prove connectedness and closedness; the
remaining finite incidence/coverage facts stay explicit OWN obligations. -/
theorem gluedCollarUnion_eq_component
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    [PreconnectedSpace Y] {ι : Type w} [Finite ι]
    (p m : ι → C(Y × Ici (0 : ℝ), X))
    (hp : ∀ i, IsClosedEmbedding (p i)) (hm : ∀ i, IsClosedEmbedding (m i))
    (hzero : ∀ i y, p i (y, ⟨0, by simp⟩) = m i (y, ⟨0, by simp⟩))
    (hdisjoint : ∀ i j, i ≠ j →
      Disjoint (range (p i) ∪ range (m i)) (range (p j) ∪ range (m j)))
    (hcover : ⋃ i, range (p i) ∪ range (m i) = univ)
    (i : ι) {x : X} (hx : x ∈ range (p i) ∪ range (m i)) :
    connectedComponent x = range (p i) ∪ range (m i) := by
  apply component_eq_of_finite_closed_partition
    (fun i => range (p i) ∪ range (m i)) ?_ ?_ hdisjoint hcover i hx
  · intro j
    exact (hp j).isClosed_range.union (hm j).isClosed_range
  · intro j
    rw [← gluedCollarMap_range (p j) (m j) (hzero j)]
    exact isPreconnected_range (gluedCollarMap_continuous (p j) (m j) (hzero j))

end WP.V5.Stage1.SupportFilling
