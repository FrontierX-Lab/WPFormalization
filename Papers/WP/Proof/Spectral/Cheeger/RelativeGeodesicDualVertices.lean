import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualWalls
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicNativePartition
import Papers.WP.Proof.Geometry.ActualCyclicFaceFrontier.NativeTopology

/-! The actual complementary chambers and endpoints of collared geodesic walls. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Spectral.RelativeGeodesic

open Set _root_.Topology
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

section Components

variable {X : Type*} [TopologicalSpace X] {carrier wall : Set X}

/-- A component of the complement, viewed in the original surface. -/
def complementRegion (carrier : Set X) (v : ConnectedComponents (carrierᶜ : Set X)) : Set X :=
  Subtype.val '' {p | ConnectedComponents.mk p = v}

theorem complementRegion_mk (p : (carrierᶜ : Set X)) :
    complementRegion carrier (ConnectedComponents.mk p) = connectedComponentIn carrierᶜ p.val := by
  rw [connectedComponentIn_eq_image p.property, complementRegion]
  congr 1
  ext q
  exact ConnectedComponents.coe_eq_coe'

theorem complementRegion_connected (v : ConnectedComponents (carrierᶜ : Set X)) :
    IsConnected (complementRegion carrier v) := by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe v
  rw [complementRegion_mk]
  exact isConnected_connectedComponentIn_iff.mpr p.property

theorem complementRegion_open [LocallyConnectedSpace X] (h : IsClosed carrier)
    (v : ConnectedComponents (carrierᶜ : Set X)) : IsOpen (complementRegion carrier v) := by
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe v
  rw [complementRegion_mk]
  exact h.isOpen_compl.connectedComponentIn

theorem complementRegion_subset (v : ConnectedComponents (carrierᶜ : Set X)) :
    complementRegion carrier v ⊆ carrierᶜ := fun _ ⟨p, _, he⟩ => he ▸ p.property

theorem complementRegion_disjoint {u v : ConnectedComponents (carrierᶜ : Set X)} (h : u ≠ v) :
    Disjoint (complementRegion carrier u) (complementRegion carrier v) := by
  refine disjoint_left.mpr ?_
  rintro x ⟨p, hp, he⟩ ⟨q, hq, he'⟩
  have hpq : p = q := Subtype.ext (he.trans he'.symm)
  exact h (hp.symm.trans (hpq ▸ hq))

theorem iUnion_complementRegion (carrier : Set X) :
    (⋃ v, complementRegion carrier v) = carrierᶜ := by
  refine Subset.antisymm (iUnion_subset complementRegion_subset) ?_
  intro p hp
  let q : (carrierᶜ : Set X) := ⟨p, hp⟩
  exact mem_iUnion.mpr ⟨ConnectedComponents.mk q, q, rfl, rfl⟩

private theorem closure_complementRegion_subset (v : ConnectedComponents (carrierᶜ : Set X)) :
    closure (complementRegion carrier v) ⊆ complementRegion carrier v ∪ carrier := by
  apply WP.V5.Stage1.NativeFaceMetric.closure_subset_union_of_closed_complement
    carrier _ (complementRegion_subset v)
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe v
  have he : (Subtype.val : (carrierᶜ : Set X) → X) ⁻¹'
      complementRegion carrier (ConnectedComponents.mk p) = connectedComponent p := by
    rw [complementRegion, preimage_image_eq _ Subtype.val_injective]
    ext q
    exact ConnectedComponents.coe_eq_coe'
  change IsClosed ((Subtype.val : (carrierᶜ : Set X) → X) ⁻¹'
    complementRegion carrier (ConnectedComponents.mk p))
  rw [he]
  exact isClosed_connectedComponent

/-- The endpoints of a collared wall are its two actual complementary chambers. -/
structure WallComplementEndpoints (w : TwoSidedWall wall carrier) where
  vertex : Fin 2 → ConnectedComponents (carrierᶜ : Set X)
  left_subset : w.left ⊆ complementRegion carrier (vertex 0)
  right_subset : w.right ⊆ complementRegion carrier (vertex 1)
  incident : ∀ v, (wall ∩ closure (complementRegion carrier v)).Nonempty ↔
    (∃ k, vertex k = v)

/-- The whole wall lies in the frontier of either endpoint region. -/
theorem WallComplementEndpoints.incident_frontier {w : TwoSidedWall wall carrier}
    (W : WallComplementEndpoints w) (hWall : wall.Nonempty) (hsub : wall ⊆ carrier)
    (v : ConnectedComponents (carrierᶜ : Set X)) :
    (∃ k, W.vertex k = v) ↔ wall ⊆ frontier (complementRegion carrier v) := by
  constructor
  · rintro ⟨k, rfl⟩ x hx
    refine ⟨?_, fun hi => complementRegion_subset _ (interior_subset hi) (hsub hx)⟩
    fin_cases k
    · exact closure_mono W.left_subset (w.wall_in_left_closure hx)
    · exact closure_mono W.right_subset (w.wall_in_right_closure hx)
  · intro hFront
    obtain ⟨x, hx⟩ := hWall
    exact (W.incident v).1 ⟨x, hx, (hFront hx).1⟩

theorem TwoSidedWall.complementEndpoints (w : TwoSidedWall wall carrier)
    (hWall : wall.Nonempty) (hsub : wall ⊆ carrier) :
    Nonempty (WallComplementEndpoints w) := by
  have hArm (arm : Set X) (hCl : wall ⊆ closure arm) : arm.Nonempty := by
    by_contra hn
    obtain ⟨x, hx⟩ := hWall
    have hy := hCl hx
    rw [not_nonempty_iff_eq_empty.mp hn, closure_empty] at hy
    exact Set.notMem_empty x hy
  obtain ⟨a, ha⟩ := hArm _ w.wall_in_left_closure
  obtain ⟨b, hb⟩ := hArm _ w.wall_in_right_closure
  have haSub : w.left ⊆ carrierᶜ := fun _ hx hk => disjoint_left.mp w.left_avoids hx hk
  have hbSub : w.right ⊆ carrierᶜ := fun _ hx hk => disjoint_left.mp w.right_avoids hx hk
  let a' : (carrierᶜ : Set X) := ⟨a, haSub ha⟩
  let b' : (carrierᶜ : Set X) := ⟨b, hbSub hb⟩
  let v : Fin 2 → ConnectedComponents (carrierᶜ : Set X) :=
    Fin.cases (ConnectedComponents.mk a') (fun _ => ConnectedComponents.mk b')
  have hLeft : w.left ⊆ complementRegion carrier (v 0) := by
    change w.left ⊆ complementRegion carrier (ConnectedComponents.mk a')
    rw [complementRegion_mk]
    exact w.left_preconnected.subset_connectedComponentIn ha haSub
  have hRight : w.right ⊆ complementRegion carrier (v 1) := by
    change w.right ⊆ complementRegion carrier (ConnectedComponents.mk b')
    rw [complementRegion_mk]
    exact w.right_preconnected.subset_connectedComponentIn hb hbSub
  refine ⟨⟨v, hLeft, hRight, fun j => ⟨?_, ?_⟩⟩⟩
  · rintro ⟨x, hx, hc⟩
    obtain ⟨p, hp, hpc⟩ := mem_closure_iff.mp hc w.neighborhood w.open_neighborhood
      (w.contains_wall hx)
    have hNP : p ∉ wall := fun hw => complementRegion_subset j hpc (hsub hw)
    have hpLR : p ∈ w.left ∪ w.right := by
      rw [← w.decomposition]
      exact ⟨hp, hNP⟩
    have hsame (k : Fin 2) (hpk : p ∈ complementRegion carrier (v k)) : v k = j := by
      by_contra h
      exact disjoint_left.mp (complementRegion_disjoint h) hpk hpc
    rcases hpLR with hpL | hpR
    · exact ⟨0, hsame 0 (hLeft hpL)⟩
    · exact ⟨1, hsame 1 (hRight hpR)⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨x, hx⟩ := hWall
    refine ⟨x, hx, ?_⟩
    fin_cases k
    · exact closure_mono hLeft (w.wall_in_left_closure hx)
    · exact closure_mono hRight (w.wall_in_right_closure hx)

/-- Each chamber meets a collar when a wall is present. Two endpoints per
wall therefore suffice to enumerate all chambers. -/
theorem finite_complementComponents_of_walls [PreconnectedSpace X] [LocallyConnectedSpace X]
    {ι : Type*} [Finite ι] (wall : ι → Set X) (hCarrier : carrier = ⋃ i, wall i)
    (hClosed : IsClosed carrier) (hWall : ∀ i, (wall i).Nonempty)
    (w : ∀ i, TwoSidedWall (wall i) carrier)
    (W : ∀ i, WallComplementEndpoints (w i)) : Finite (ConnectedComponents (carrierᶜ : Set X)) := by
  classical
  by_cases hι : Nonempty ι
  · apply Finite.of_surjective (fun i : ι × Fin 2 => (W i.1).vertex i.2)
    intro v
    have hMeet : (carrier ∩ closure (complementRegion carrier v)).Nonempty := by
      by_contra hn
      have hEq : closure (complementRegion carrier v) = complementRegion carrier v := by
        apply Subset.antisymm ?_ subset_closure
        intro x hx
        rcases closure_complementRegion_subset v hx with hr | hk
        · exact hr
        · exact (hn ⟨x, hk, hx⟩).elim
      have hClopen : IsClopen (complementRegion carrier v) :=
        ⟨by rw [← hEq]; exact isClosed_closure, complementRegion_open hClosed v⟩
      have hAll := hClopen.eq_univ (complementRegion_connected v).nonempty
      obtain ⟨i⟩ := hι
      obtain ⟨x, hx⟩ := hWall i
      have hK : x ∈ carrier := hCarrier.symm ▸ mem_iUnion.mpr ⟨i, hx⟩
      exact complementRegion_subset v (by rw [hAll]; exact mem_univ x) hK
    obtain ⟨x, hx, hc⟩ := hMeet
    rw [hCarrier] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨k, hk⟩ := ((W i).incident v).mp ⟨x, hi, hc⟩
    exact ⟨(i, k), hk⟩
  · let : IsEmpty ι := not_nonempty_iff.mp hι
    have he : carrier = ∅ := hCarrier.trans (by simp)
    rw [he, compl_empty]
    let : PreconnectedSpace (univ : Set X) := Subtype.preconnectedSpace isPreconnected_univ
    infer_instance

end Components

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "Y" => Space Γ C

omit [DiscreteTopology ↥Δ] in
theorem finiteCut_locallyPathConnectedSpace : LocallyPathConnectedSpace Y := by
  let : LocallyPathConnectedSpace C :=
    WP.V5.Stage1.CyclicFrontier.convex_domain_locallyPathConnected C
      (pieceDomain_geodesicallyConvex Δ F z)
  exact (restrictedProjection_openQuotient Γ C (pieceDomain_invariant Δ F z)).isQuotientMap
    |>.locallyPathConnectedSpace

theorem finiteGeodesicPartition_twoSidedWall {D : Set Y}
    (P : FiniteGeodesicPartition Δ hf F hs hd z hz D) (c : P.family) :
    Nonempty (TwoSidedWall (finiteCutTrace Δ hf F hs hd z hz c.val) (frontier D)) := by
  rw [P.frontier_eq]
  apply finiteCut_geodesicWalls Δ hf F hs hd z hz P.family ?_ P.disjoint c.val c.property
  intro d hD
  refine ⟨?_, P.simple d hD⟩
  rintro _ ⟨t, rfl⟩
  let a := finiteCutAxis Δ hf F hs hd z hz d
  let Q := finiteCutQuotientSurface Δ hf F hs hd z hz
  have hRel := P.internal d hD (show Q.project (a.axis t) ∈ finiteCutTrace Δ hf F hs hd z hz d
    from ⟨a.axis t, mem_range_self t, rfl⟩)
  change (Q.project (a.axis t)).val ∈ interior (imageDomain Γ C) at hRel
  rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz _ (a.in_domain t)] at hRel
  have hRel' : a.axis t ∈ OrbitSurface.projection Γ ⁻¹' interior (imageDomain Γ C) := hRel
  rw [preimage_interior Γ C (pieceDomain_invariant Δ F z),
    pieceDomain_interior_eq_component Δ F z hz] at hRel'
  exact hRel'

theorem finiteGeodesicPartition_finite_components {D : Set Y}
    (P : FiniteGeodesicPartition Δ hf F hs hd z hz D) :
    Finite (ConnectedComponents ((frontier D)ᶜ : Set Y)) := by
  classical
  let : PreconnectedSpace C :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn.closure
  let : PreconnectedSpace Y := ⟨by
    rw [← (restrictedProjection_surjective Γ C).range_eq]
    exact isPreconnected_range (continuous_restrictedProjection Γ C)⟩
  let : LocallyPathConnectedSpace Y := finiteCut_locallyPathConnectedSpace Δ F z
  let wall (c : P.family) : Set Y := finiteCutTrace Δ hf F hs hd z hz c.val
  have hCarrier : frontier D = ⋃ c : P.family, wall c := by
    rw [P.frontier_eq]
    ext x
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨c, hc, hx⟩ := mem_iUnion₂.mp h
      exact mem_iUnion.mpr ⟨⟨c, hc⟩, hx⟩
    · obtain ⟨c, hx⟩ := mem_iUnion.mp h
      exact mem_iUnion₂.mpr ⟨c.val, c.property, hx⟩
  have hWall (c : P.family) : (wall c).Nonempty := (range_nonempty _).image _
  let w (c : P.family) : TwoSidedWall (wall c) (frontier D) :=
    (finiteGeodesicPartition_twoSidedWall Δ hf F hs hd z hz P c).some
  let W (c : P.family) : WallComplementEndpoints (w c) :=
    ((w c).complementEndpoints (hWall c) (hCarrier.symm ▸ subset_iUnion wall c)).some
  exact finite_complementComponents_of_walls (X := Y) wall hCarrier isClosed_frontier hWall w W

end WP.Spectral.RelativeGeodesic

