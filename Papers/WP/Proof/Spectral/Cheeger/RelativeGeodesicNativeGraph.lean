import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDualMass
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicNativeCoarsening
import Papers.WP.Proof.Geometry.ActualCollisionCoreEscape.Area

/-! The finite dual graph and its connected coarsenings on the original piece. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.CollisionCoreEscape WP.External

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C

theorem finiteCut_open_area_positive {D : Set X} (hD : IsOpen D) (hne : D.Nonempty) :
    0 < canonicalArea Γ C D := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨p, rfl⟩ := restrictedProjection_surjective Γ C x
  have hpre : IsOpen (restrictedProjection Γ C ⁻¹' D) :=
    hD.preimage (continuous_restrictedProjection Γ C)
  obtain ⟨V, hV, he⟩ := isOpen_induced_iff.mp hpre
  have hp : p ∈ Subtype.val ⁻¹' V := by
    rw [he]
    exact hx
  obtain ⟨y, hy, hyC⟩ := mem_closure_iff.mp p.property V hV hp
  let O := V ∩ FiniteCut.cutComponent Δ F z
  have hO : IsOpen O := hV.inter (cutComponent_open Δ F z)
  have hpos := actual_open_projection_area_positive Γ O hO ⟨y, hy, hyC⟩
  rw [canonicalArea_apply Γ C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)]
  refine hpos.trans_le (measure_mono ?_)
  rintro _ ⟨u, hu, rfl⟩
  let u' : C := ⟨u, subset_closure hu.2⟩
  refine ⟨restrictedProjection Γ C u', ?_, rfl⟩
  change u' ∈ restrictedProjection Γ C ⁻¹' D
  rw [← he]
  exact hu.1

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (hz : z ∈ cutOpen Δ F)

local notation "ν" => canonicalArea Γ C
local notation "traceY" => finiteCutTrace Δ hf F hs hd z hz

/-- The dual graph and all its connected coarsenings live on the same
original piece. Only the incidence of this deterministic graph is used. -/
theorem finiteCut_nativeGeodesicGraph : NativeGeodesicGraphTarget Δ hf F hs hd z hz := by
  classical
  intro D P
  let V := ConnectedComponents ((frontier D)ᶜ : Set X)
  let : Finite V := finiteGeodesicPartition_finite_components Δ hf F hs hd z hz P
  let : Fintype V := Fintype.ofFinite V
  let vertex := (Fintype.equivFin V).symm
  let edge := (Fintype.equivFin P.family).symm
  let wall (e : Fin (Fintype.card P.family)) : Set X := traceY (edge e).val
  let region (j : Fin (Fintype.card V)) : Set X := complementRegion (frontier D) (vertex j)
  have hWall (e : Fin (Fintype.card P.family)) : (wall e).Nonempty := (range_nonempty _).image _
  have hCover : frontier D = ⋃ e, wall e := by
    rw [P.frontier_eq]
    apply Subset.antisymm
    · intro p hp
      obtain ⟨c, hc, hp⟩ := mem_iUnion₂.mp hp
      exact mem_iUnion.mpr ⟨edge.symm ⟨c, hc⟩, by simpa only [wall, edge.apply_symm_apply]⟩
    · rintro p hp
      obtain ⟨e, he⟩ := mem_iUnion.mp hp
      exact mem_iUnion₂.mpr ⟨(edge e).val, (edge e).property, he⟩
  let w (e : Fin (Fintype.card P.family)) : TwoSidedWall (wall e) (frontier D) :=
    (finiteGeodesicPartition_twoSidedWall Δ hf F hs hd z hz P (edge e)).some
  let W (e : Fin (Fintype.card P.family)) : WallComplementEndpoints (w e) :=
    ((w e).complementEndpoints (hWall e) (hCover.symm ▸ subset_iUnion wall e)).some
  let g : MulticurveCutData 0 (Fintype.card P.family) :=
    { components := Fintype.card V
      genus := fun _ => 0
      cuspVertex := fun i => Fin.elim0 i
      edgeVertex := fun (e,k) => vertex.symm ((W e).vertex k) }
  let : PreconnectedSpace C := Subtype.preconnectedSpace isPreconnected_connectedComponentIn.closure
  let : PreconnectedSpace X := ⟨by
    rw [← (restrictedProjection_surjective Γ C).range_eq]
    exact isPreconnected_range (continuous_restrictedProjection Γ C)⟩
  let : LocallyPathConnectedSpace X := finiteCut_locallyPathConnectedSpace Δ F z
  let : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr
    (finiteCutQuotientSurface Δ hf F hs hd z hz).finite_area⟩
  have hν := finiteGeodesicPartition_frontier_area_zero Δ hf F hs hd z hz P
  have hV : Nonempty (Fin g.components) := by
    let base : C := ⟨z, subset_closure (FiniteCut.mem_cutComponent Δ F z hz)⟩
    have ht : 0 < ν univ := finiteCut_open_area_positive Δ F z isOpen_univ
      ⟨restrictedProjection Γ C base, mem_univ _⟩
    have hne : ((frontier D)ᶜ : Set X).Nonempty := nonempty_compl.mpr
      (fun h => ht.ne' (h ▸ hν))
    obtain ⟨x, hx⟩ := hne
    exact ⟨vertex.symm (ConnectedComponents.mk ⟨x, hx⟩)⟩
  let R : CollaredRegions X g :=
    { region := region
      wall := wall
      region_open := fun j => complementRegion_open isClosed_frontier (vertex j)
      region_connected := fun j => complementRegion_connected (vertex j)
      region_disjoint := fun _ _ h => complementRegion_disjoint (vertex.injective.ne h)
      walls_disjoint := fun e d h =>
        P.disjoint (edge e).val (edge e).property (edge d).val (edge d).property
          (fun h' => h (edge.injective (Subtype.ext h')))
      wall_nonempty := hWall
      covers_complement := by
        rw [vertex.surjective.iUnion_comp (complementRegion (frontier D)),
          iUnion_complementRegion, ← hCover]
      collar := fun e =>
        { w e with
          left_avoids := hCover ▸ (w e).left_avoids
          right_avoids := hCover ▸ (w e).right_avoids }
      left_region := fun e => by
        change (w e).left ⊆ complementRegion (frontier D) (vertex (vertex.symm ((W e).vertex 0)))
        rw [vertex.apply_symm_apply]
        exact (W e).left_subset
      right_region := fun e => by
        change (w e).right ⊆ complementRegion (frontier D) (vertex (vertex.symm ((W e).vertex 1)))
        rw [vertex.apply_symm_apply]
        exact (W e).right_subset }
  obtain ⟨hTotal, U, hSide, hMass⟩ :=
    finiteGeodesicPartition_vertex_mass Δ hf F hs hd z hz P vertex
  refine ⟨{
    cusps := 0
    edges := Fintype.card P.family
    graph := g
    connected := R.graph_connected hV
    vertex := vertex
    edge := edge
    incident := ?_
    smallerBlock := U
    smallerSide := hSide
    vertex_pos := ?_
    totalMass := by simpa only [vertexMass] using hTotal
    smallerMass := hMass
    realizeCoarsening := ?_ }⟩
  · intro e j
    change (∃ k : Fin 2, vertex.symm ((W e).vertex k) = j) ↔ wall e ⊆ frontier (region j)
    rw [← (W e).incident_frontier (hWall e) (hCover.symm ▸ subset_iUnion wall e) (vertex j)]
    simp only [Equiv.symm_apply_eq]
  · intro j
    exact ENNReal.toReal_pos (finiteCut_open_area_positive Δ F z
      (R.region_open j) (R.region_connected j).nonempty).ne' (measure_ne_top ν _)
  · -- Native coarsenings retain exactly the crossing geodesics.
    exact finiteGeodesicPartition_coarsen Δ hf F hs hd z hz P g edge R (fun _ => rfl)

end WP.Spectral.RelativeGeodesic
