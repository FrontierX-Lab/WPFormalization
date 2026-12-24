import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeReturningSpine

/-! A cusp waist made of two genuine geodesic chords, together with its
original exterior connector, gives an actual collared three-edge network. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.LeafNeighborhood

open WP.Geometry.HyperbolicModel WP.Critical.ShortConfiguration
open WP.External.ShortRegularNeighborhoodGeometry WP.V5.Stage1.GeodesicNeighborhood
open WP.V5.Stage1.ExteriorArc WP.V5.Stage1.SupportRelativeCandidate

/-- The three closed geometric edges have the same two real vertices and
pairwise disjoint open edges. Their native collar retains each literal edge. -/
theorem collared_three_cusp_edges
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a : Fin 3 → ℝ → ℍ) (L : Fin 3 → ℝ) (hL : ∀ i, 0 < L i)
    (ha : ∀ i, Isometry (a i))
    (x y : OrbitSurface Γ) (hxy : x ≠ y)
    (hStart : ∀ i, OrbitSurface.projection Γ (a i 0) = (![x, y, y] : Fin 3 → OrbitSurface Γ) i)
    (hEnd : ∀ i, OrbitSurface.projection Γ (a i (L i)) = (![y, x, x] : Fin 3 → OrbitSurface Γ) i)
    (hInj : ∀ i, InjOn (OrbitSurface.projection Γ ∘ a i) (Icc 0 (L i)))
    (hDisj : ∀ i j, i ≠ j →
      Disjoint ((OrbitSurface.projection Γ ∘ a i) '' Ioo 0 (L i))
        ((OrbitSurface.projection Γ ∘ a j) '' Ioo 0 (L j))) :
    ∃ (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (D : NeighborhoodData N),
      N.support = ⋃ i, (OrbitSurface.projection Γ ∘ a i) '' Icc 0 (L i) ∧
      NeighborhoodSpineCollars D ∧ N.vertices.card = 2 ∧ Nat.card N.Edge = 3 ∧
      Nonempty (RecordedThreeEdges N (fun _ => 0) L
        (fun i => OrbitSurface.projection Γ ∘ a i)) := by
  classical
  have hEnds (i : Fin 3) :
      ({OrbitSurface.projection Γ (a i 0), OrbitSurface.projection Γ (a i (L i))} :
        Finset (OrbitSurface Γ)) = {x,y} := by
    rw [hStart,hEnd]
    fin_cases i <;> simp [Finset.pair_comm]
  let N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ) :=
    { vertices := {x,y}
      Edge := Fin 3
      start _ := 0
      finish := L
      curve i := OrbitSurface.projection Γ ∘ a i
      interval_pos := hL
      lipschitz i := projected_geodesic_lipschitz Γ (a i) (ha i)
      start_vertex i := by rw [← hEnds i]; exact Finset.mem_insert_self _ _
      finish_vertex i := by
        rw [← hEnds i]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      interval_injective i := (hInj i).mono Ico_subset_Icc_self
      interior_avoids i := by
        rw [← hEnds i]
        apply Set.disjoint_left.mpr
        rintro _ ⟨t,ht,rfl⟩ hV
        change OrbitSurface.projection Γ (a i t) ∈
          ({OrbitSurface.projection Γ (a i 0), OrbitSurface.projection Γ (a i (L i))} :
            Finset (OrbitSurface Γ)) at hV
        rcases Finset.mem_insert.mp hV with hV | hV
        · have he := hInj i ⟨ht.1.le,ht.2.le⟩ ⟨le_rfl,(hL i).le⟩ hV
          exact ht.1.ne' he
        · have hV := Finset.mem_singleton.mp hV
          have he := hInj i ⟨ht.1.le,ht.2.le⟩ ⟨(hL i).le,le_rfl⟩ hV
          exact ht.2.ne he
      interiors_disjoint := hDisj
      vertices_covered := by
        intro z hz
        change z ∈ ({x,y} : Finset (OrbitSurface Γ)) at hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨0,by simpa using hStart 0⟩
        · obtain rfl := Finset.mem_singleton.mp hz
          exact ⟨1,by simpa using hStart 1⟩ }
  have hGeo : ProjectedGeodesicEdges Γ N := fun i => ⟨a i,ha i,fun _ => rfl⟩
  obtain ⟨D,_,hColl⟩ := WP.V5.Stage1.SupportRelativeClassical.collared_small_regular_neighborhood
    Γ N hGeo univ isOpen_univ (subset_univ _)
  refine ⟨N,D,rfl,hColl,?_,by simp [N],⟨Equiv.refl _,rfl,rfl,rfl⟩⟩
  simp [N,hxy]

end WP.V5.Stage1.LeafNeighborhood
