import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicWallFrontier
import Papers.WP.Proof.External.MulticurveCutData

/-! Coarsening the actual complementary regions by retaining only the walls
whose endpoints have different colors. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal
open WP.External

namespace WP.Spectral.RelativeGeodesic

/-- The actual complementary regions of a finite collection of disjoint
two-sided walls, with the two arms in the regions specified by the graph. -/
structure CollaredRegions (X : Type*) [TopologicalSpace X] {n r : ℕ}
    (G : MulticurveCutData n r) where
  region : Fin G.components → Set X
  wall : Fin r → Set X
  region_open : ∀ j, IsOpen (region j)
  region_connected : ∀ j, IsConnected (region j)
  region_disjoint : Pairwise (fun j k => Disjoint (region j) (region k))
  walls_disjoint : Pairwise (fun e f => Disjoint (wall e) (wall f))
  wall_nonempty : ∀ e, (wall e).Nonempty
  covers_complement : (⋃ j, region j) = (⋃ e, wall e)ᶜ
  collar : ∀ e, TwoSidedWall (wall e) (⋃ f, wall f)
  left_region : ∀ e, (collar e).left ⊆ region (G.edgeVertex (e, 0))
  right_region : ∀ e, (collar e).right ⊆ region (G.edgeVertex (e, 1))

namespace CollaredRegions

variable {X : Type*} [TopologicalSpace X] {n r : ℕ} {G : MulticurveCutData n r}
  (R : CollaredRegions X G)

abbrev Block (_ : CollaredRegions X G) := Finset (Fin G.components)

private theorem mem_internal_iff (U : R.Block) (e : Fin r) :
    e ∈ G.internalEdges U ↔ G.edgeVertex (e, 0) ∈ U ∧ G.edgeVertex (e, 1) ∈ U := by
  simp [MulticurveCutData.internalEdges]

private theorem mem_crossing_iff (U : R.Block) (e : Fin r) :
    e ∈ G.crossingEdges U ↔ Xor (G.edgeVertex (e, 0) ∈ U) (G.edgeVertex (e, 1) ∈ U) := by
  simp [MulticurveCutData.crossingEdges]

/-- Add the walls between two regions of the chosen block. -/
def side (U : R.Block) : Set X :=
  (⋃ j ∈ U, R.region j) ∪ ⋃ e ∈ G.internalEdges U, R.wall e

def crossingCarrier (U : R.Block) : Set X := ⋃ e ∈ G.crossingEdges U, R.wall e

private theorem region_subset_side {U : R.Block} {j : Fin G.components} (hj : j ∈ U) :
    R.region j ⊆ R.side U := fun _ h => Or.inl (mem_iUnion₂.mpr ⟨j, hj, h⟩)

private theorem wall_subset_side {U : R.Block} {e : Fin r} (he : e ∈ G.internalEdges U) :
    R.wall e ⊆ R.side U := fun _ h => Or.inr (mem_iUnion₂.mpr ⟨e, he, h⟩)

private theorem region_avoids_wall (j : Fin G.components) (e : Fin r) :
    Disjoint (R.region j) (R.wall e) := by
  apply disjoint_left.mpr
  intro x xj xe
  have hx : x ∈ ⋃ j, R.region j := mem_iUnion.mpr ⟨j, xj⟩
  rw [R.covers_complement] at hx
  exact hx (mem_iUnion.mpr ⟨e, xe⟩)

private theorem wall_subset_closure_left (e : Fin r) :
    R.wall e ⊆ closure (R.region (G.edgeVertex (e, 0))) :=
  (R.collar e).wall_in_left_closure.trans (closure_mono (R.left_region e))

private theorem wall_subset_closure_right (e : Fin r) :
    R.wall e ⊆ closure (R.region (G.edgeVertex (e, 1))) :=
  (R.collar e).wall_in_right_closure.trans (closure_mono (R.right_region e))

theorem isOpen_side (U : R.Block) : IsOpen (R.side U) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  rcases hx with h | h
  · obtain ⟨j, hj, h⟩ := mem_iUnion₂.mp h
    exact ⟨R.region j, R.region_subset_side hj, R.region_open j, h⟩
  · obtain ⟨e, he, h⟩ := mem_iUnion₂.mp h
    have hEnds := (R.mem_internal_iff U e).mp he
    let w := R.collar e
    refine ⟨w.neighborhood, ?_, w.open_neighborhood, w.contains_wall h⟩
    intro y hy
    by_cases hyw : y ∈ R.wall e
    · exact R.wall_subset_side he hyw
    · have hArm : y ∈ w.left ∪ w.right :=
        w.decomposition ▸ (⟨hy, hyw⟩ : y ∈ w.neighborhood \ R.wall e)
      rcases hArm with hL | hR
      · exact R.region_subset_side hEnds.1 (R.left_region e hL)
      · exact R.region_subset_side hEnds.2 (R.right_region e hR)

private theorem edgeSide (U : R.Block) (e : Fin r) :
    e ∈ G.internalEdges U ∨ e ∈ G.internalEdges (Finset.univ \ U) ∨ e ∈ G.crossingEdges U := by
  rw [R.mem_internal_iff, R.mem_internal_iff, R.mem_crossing_iff]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Xor]
  tauto

private theorem all_regions_walls (x : X) (U : R.Block) :
    x ∈ R.side U ∨ x ∈ R.side (Finset.univ \ U) ∨ x ∈ R.crossingCarrier U := by
  classical
  by_cases hx : x ∈ ⋃ e, R.wall e
  · obtain ⟨e, he⟩ := mem_iUnion.mp hx
    rcases R.edgeSide U e with hs | hs | hs
    · exact Or.inl (R.wall_subset_side hs he)
    · exact Or.inr (Or.inl (R.wall_subset_side hs he))
    · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨e, hs, he⟩))
  · have hu : x ∈ ⋃ j, R.region j := R.covers_complement ▸ hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hu
    by_cases hjU : j ∈ U
    · exact Or.inl (R.region_subset_side hjU hj)
    · exact Or.inr (Or.inl (R.region_subset_side (by simp [hjU]) hj))

private theorem side_disjoint_complement (U : R.Block) :
    Disjoint (R.side U) (R.side (Finset.univ \ U)) := by
  apply disjoint_left.mpr
  intro x hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · obtain ⟨a, ha, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨b, hb, hy⟩ := mem_iUnion₂.mp hy
    have hab : a ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ ha)
    exact disjoint_left.mp (R.region_disjoint hab) hx hy
  · obtain ⟨a, _, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨b, _, hy⟩ := mem_iUnion₂.mp hy
    exact disjoint_left.mp (R.region_avoids_wall a b) hx hy
  · obtain ⟨a, _, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨b, _, hy⟩ := mem_iUnion₂.mp hy
    exact disjoint_left.mp (R.region_avoids_wall b a) hy hx
  · obtain ⟨a, ha, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨b, hb, hy⟩ := mem_iUnion₂.mp hy
    have hab : a ≠ b := by
      intro h
      subst b
      exact (Finset.mem_sdiff.mp ((R.mem_internal_iff _ _).mp hb).1).2
        ((R.mem_internal_iff _ _).mp ha).1
    exact disjoint_left.mp (R.walls_disjoint hab) hx hy

private theorem side_disjoint_crossing (U : R.Block) :
    Disjoint (R.side U) (R.crossingCarrier U) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨b, hb, hy⟩ := mem_iUnion₂.mp hy
  rcases hx with hx | hx
  · obtain ⟨a, _, hx⟩ := mem_iUnion₂.mp hx
    exact disjoint_left.mp (R.region_avoids_wall a b) hx hy
  · obtain ⟨a, ha, hx⟩ := mem_iUnion₂.mp hx
    have hab : a ≠ b := by
      intro h
      subst b
      have hInt := (R.mem_internal_iff U a).mp ha
      have hCross := (R.mem_crossing_iff U a).mp hb
      simp [Xor, hInt.1, hInt.2] at hCross
    exact disjoint_left.mp (R.walls_disjoint hab) hx hy

theorem crossingCarrier_complement (U : R.Block) :
    R.crossingCarrier (Finset.univ \ U) = R.crossingCarrier U := by
  have hEdges : G.crossingEdges (Finset.univ \ U) = G.crossingEdges U := by
    ext e
    rw [R.mem_crossing_iff, R.mem_crossing_iff]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Xor]
    tauto
  simp only [crossingCarrier, hEdges]

private theorem crossing_subset_closure_side (U : R.Block) :
    R.crossingCarrier U ⊆ closure (R.side U) := by
  intro x hx
  obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
  have h : Xor (G.edgeVertex (e, 0) ∈ U) (G.edgeVertex (e, 1) ∈ U) :=
    (R.mem_crossing_iff U e).mp he
  have hEnds : G.edgeVertex (e, 0) ∈ U ∨ G.edgeVertex (e, 1) ∈ U := by
    unfold Xor at h
    tauto
  rcases hEnds with hL | hR
  · exact closure_mono (R.region_subset_side hL) (R.wall_subset_closure_left e hx)
  · exact closure_mono (R.region_subset_side hR) (R.wall_subset_closure_right e hx)

private theorem complement_side_avoids_closure (U : R.Block) :
    R.side (Finset.univ \ U) ⊆ (closure (R.side U))ᶜ := by
  intro x hx hx'
  have hSub : R.side U ⊆ (R.side (Finset.univ \ U))ᶜ :=
    fun _ h h' => disjoint_left.mp (R.side_disjoint_complement U) h h'
  exact (closure_minimal hSub (R.isOpen_side (Finset.univ \ U)).isClosed_compl hx') hx

/-- Filling same-color walls leaves exactly the crossing walls as the
frontier. Each crossing wall is incident to both remaining open sides. -/
theorem frontier_side (U : R.Block) :
    frontier (R.side U) = R.crossingCarrier U := by
  rw [(R.isOpen_side U).frontier_eq]
  apply Subset.antisymm
  · intro x hx
    rcases R.all_regions_walls x U with h | h | h
    · exact (hx.2 h).elim
    · exact (R.complement_side_avoids_closure U h hx.1).elim
    · exact h
  · intro x hx
    exact ⟨R.crossing_subset_closure_side U hx,
      fun hs => disjoint_left.mp (R.side_disjoint_crossing U) hs hx⟩

theorem interior_complement_side (U : R.Block) :
    interior (R.side U)ᶜ = R.side (Finset.univ \ U) := by
  rw [interior_compl]
  apply Subset.antisymm
  · intro x hx
    rcases R.all_regions_walls x U with h | h | h
    · exact (hx (subset_closure h)).elim
    · exact h
    · exact (hx (R.crossing_subset_closure_side U h)).elim
  · exact R.complement_side_avoids_closure U

theorem regularOpen_side (U : R.Block) :
    interior (closure (R.side U)) = R.side U := by
  have h := R.interior_complement_side (Finset.univ \ U)
  rw [Finset.sdiff_sdiff_self_left, Finset.univ_inter] at h
  have hc : (R.side (Finset.univ \ U))ᶜ = closure (R.side U) := by
    rw [← R.interior_complement_side U, interior_compl, compl_compl]
  rwa [hc] at h


private def edgeChunk (e : Fin r) : Set X :=
  (R.region (G.edgeVertex (e, 0)) ∪ R.region (G.edgeVertex (e, 1))) ∪ R.wall e

private theorem isConnected_edgeChunk (e : Fin r) : IsConnected (R.edgeChunk e) := by
  have h (j : Fin G.components) (hClosure : R.wall e ⊆ closure (R.region j)) :
      IsConnected (R.region j ∪ R.wall e) :=
    (R.region_connected j).subset_closure subset_union_left
      (union_subset subset_closure hClosure)
  obtain ⟨x, hx⟩ := R.wall_nonempty e
  have hUnion := IsConnected.union ⟨x, Or.inr hx, Or.inr hx⟩
    (h _ (R.wall_subset_closure_left e)) (h _ (R.wall_subset_closure_right e))
  convert hUnion using 1
  ext x
  simp only [edgeChunk, mem_union]
  tauto

private theorem edgeChunk_subset_side (U : R.Block) (e : Fin r) (he : e ∈ G.internalEdges U) :
    R.edgeChunk e ⊆ R.side U :=
  union_subset (union_subset (R.region_subset_side ((R.mem_internal_iff U e).mp he).1)
    (R.region_subset_side ((R.mem_internal_iff U e).mp he).2)) (R.wall_subset_side he)

private theorem region_subset_component_of_path (U : R.Block) {a b : Fin G.components}
    (ha : a ∈ U) {x : X} (hx : x ∈ R.region a)
    (hPath : Relation.ReflTransGen (G.AdjacentWithin U) a b) :
    R.region b ⊆ connectedComponentIn (R.side U) x := by
  induction hPath with
  | refl =>
    exact (R.region_connected a).isPreconnected.subset_connectedComponentIn hx
      (R.region_subset_side ha)
  | @tail i j _ hh ih =>
    obtain ⟨hi, hj, e, hEnds⟩ := hh
    have hEdge : e ∈ G.internalEdges U := by
      apply (R.mem_internal_iff U e).mpr
      rcases hEnds with h | h
      · exact ⟨h.1 ▸ hi, h.2 ▸ hj⟩
      · exact ⟨h.2 ▸ hj, h.1 ▸ hi⟩
    have hInI : R.region i ⊆ R.edgeChunk e := by
      rcases hEnds with h | h
      · exact fun _ hp => Or.inl (Or.inl (h.1.symm ▸ hp))
      · exact fun _ hp => Or.inl (Or.inr (h.1.symm ▸ hp))
    have hInJ : R.region j ⊆ R.edgeChunk e := by
      rcases hEnds with h | h
      · exact fun _ hp => Or.inl (Or.inr (h.2.symm ▸ hp))
      · exact fun _ hp => Or.inl (Or.inl (h.2.symm ▸ hp))
    obtain ⟨y, hy⟩ := (R.region_connected i).nonempty
    have hChunk := (R.isConnected_edgeChunk e).isPreconnected.subset_connectedComponentIn
      (hInI hy) (R.edgeChunk_subset_side U e hEdge)
    rw [← connectedComponentIn_eq (ih hy)] at hChunk
    exact hInJ.trans hChunk

/-- The coarsened open side of a connected block is connected. Every
internal edge carries the two adjacent regions into the same component. -/
theorem isConnected_side (U : R.Block) (hU : G.ConnectedWithin U) :
    IsConnected (R.side U) := by
  obtain ⟨a, ha⟩ := hU.1
  obtain ⟨x, hx⟩ := (R.region_connected a).nonempty
  have hBoth : R.side U = connectedComponentIn (R.side U) x := by
    apply Subset.antisymm _ (connectedComponentIn_subset _ _)
    intro y hy
    rcases hy with h | h
    · obtain ⟨j, hj, hy⟩ := mem_iUnion₂.mp h
      exact R.region_subset_component_of_path U ha hx (hU.2 a ha j hj) hy
    · obtain ⟨e, he, hy⟩ := mem_iUnion₂.mp h
      let j := G.edgeVertex (e, 0)
      have hj : j ∈ U := ((R.mem_internal_iff U e).mp he).1
      obtain ⟨p, hp⟩ := (R.region_connected j).nonempty
      have hpComponent := R.region_subset_component_of_path U ha hx (hU.2 a ha j hj) hp
      have hChunk := (R.isConnected_edgeChunk e).isPreconnected.subset_connectedComponentIn
        (Or.inl (Or.inl hp) : p ∈ R.edgeChunk e) (R.edgeChunk_subset_side U e he)
      rw [connectedComponentIn_eq hpComponent]
      exact hChunk (Or.inr hy)
  rw [hBoth]
  exact isConnected_connectedComponentIn_iff.mpr (R.region_subset_side ha hx)

/-- Filling internal walls of zero area preserves the sum of the original
region areas. -/
theorem measureReal_side [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (U : R.Block)
    (hNull : ∀ e, μ (R.wall e) = 0) :
    μ.real (R.side U) = ∑ j ∈ U, μ.real (R.region j) := by
  have hFill : μ (⋃ e ∈ G.internalEdges U, R.wall e) = 0 :=
    measure_biUnion_null_iff (G.internalEdges U).finite_toSet.countable |>.mpr
      (fun e _ => hNull e)
  have hRemove : μ (R.side U) = μ (⋃ j ∈ U, R.region j) := by
    apply le_antisymm _ (measure_mono subset_union_left)
    exact (measure_union_le _ _).trans_eq (by rw [hFill, add_zero])
  simp only [measureReal_def, hRemove]
  exact (measureReal_biUnion_finset (fun _ _ _ _ hij => R.region_disjoint hij)
    (fun j _ => (R.region_open j).measurableSet) (fun _ _ => measure_ne_top μ _))


include R in
/-- If the whole surface is preconnected then every region is reachable
from every other one in the dual graph. A block of reachable vertices
has no crossing walls and would otherwise form a proper clopen side. -/
theorem graph_connected [PreconnectedSpace X] (hVerts : Nonempty (Fin G.components)) :
    G.ConnectedWithin Finset.univ := by
  classical
  refine ⟨⟨hVerts.some, Finset.mem_univ _⟩, ?_⟩
  intro a _ b _
  let path : Fin G.components → Prop :=
    Relation.ReflTransGen (G.AdjacentWithin Finset.univ) a
  let U : R.Block := Finset.univ.filter path
  have hU (j : Fin G.components) : j ∈ U ↔ path j := by simp [U]
  have ha : a ∈ U := (hU a).2 Relation.ReflTransGen.refl
  have hNoCross : G.crossingEdges U = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hp := (R.mem_crossing_iff U e).mp he
    have hForward : G.edgeVertex (e, 0) ∈ U → G.edgeVertex (e, 1) ∈ U := fun h =>
      (hU _).2 (((hU _).1 h).tail ⟨Finset.mem_univ _, Finset.mem_univ _, e, Or.inl ⟨rfl, rfl⟩⟩)
    have hReverse : G.edgeVertex (e, 1) ∈ U → G.edgeVertex (e, 0) ∈ U := fun h =>
      (hU _).2 (((hU _).1 h).tail ⟨Finset.mem_univ _, Finset.mem_univ _, e, Or.inr ⟨rfl, rfl⟩⟩)
    unfold Xor at hp
    tauto
  have hFront : frontier (R.side U) = ∅ := by
    simp only [R.frontier_side, crossingCarrier, hNoCross, Finset.notMem_empty, iUnion_false,
      iUnion_empty]
  have hSideNonempty := (R.region_connected a).nonempty.mono (R.region_subset_side ha)
  have hAll : R.side U = univ :=
    (frontier_eq_empty_iff.mp hFront).resolve_left hSideNonempty.ne_empty
  apply (hU b).1
  by_contra hb
  obtain ⟨x, hx⟩ := (R.region_connected b).nonempty
  exact disjoint_left.mp (R.side_disjoint_complement U) (hAll.symm ▸ mem_univ x)
    (R.region_subset_side (by simp [hb]) hx)

end CollaredRegions
end WP.Spectral.RelativeGeodesic
