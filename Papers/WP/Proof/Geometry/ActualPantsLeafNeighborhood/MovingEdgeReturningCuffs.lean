import Papers.WP.Proof.Geometry.ActualStrongTraceCollars.Collars
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeOldWaist
import Papers.WP.Proof.Critical.ShortConfigurationRecordingEssentialBoundary
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Simple
import Papers.WP.Proof.Geometry.SourceLoopStraightening.Whole

/-! Remove the recognized old waist from the actual returning boundary. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP.Critical.ShortConfiguration WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FreeLoops
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.NeighborhoodTransport WP.V5.Stage1.SourceLoops
open scoped UpperHalfPlane MatrixGroups Classical

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))

local notation "C" => WP.Topology.FiniteCyclicInterval.classics
local notation "H" => sourceLoopStraightening B hc l
local instance movingReturningCuffsDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance movingReturningCuffsFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

/-- Transport an identified original frontier cycle and its exact primitive
member through the source isometry. -/
theorem moving_edge_source_essential_member
    (N : EmbeddedNetwork.{0,0} (OrbitSurface l.group)) (D : NeighborhoodData N)
    (j : D.rotation.BoundaryCycle N) (c : Classes.Primitive l.group)
    (hOld : (FreeLoops.primitiveLoop l.group (Classes.representative l.group c)).UnorientedFreelyHomotopic
      (NeighborhoodData.frontierLoop N D (cycleClosedLoop N D.rotation C j))) :
    (primitiveEquiv B.surface hc B.curves l).symm c ∈
      essentialGeodesics B (mapNetwork (sourceIsometry B.surface hc l) N)
        (mapNeighborhood (sourceIsometry B.surface hc l) N D) C hc H := by
  let e := primitiveEquiv B.surface hc B.curves l
  let γ := e.symm c
  let E := sourceIsometry B.surface hc l
  let u := axisToSL B.surface l (B.curves.representative γ)
  have hcEq : Classes.classOf l.group u = c := e.apply_symm_apply c
  let N' := mapNetwork E N
  let D' := mapNeighborhood E N D
  let j' : D'.rotation.BoundaryCycle N' := j
  have hu : (FreeLoops.primitiveLoop l.group u).UnorientedFreelyHomotopic
      (FreeLoops.primitiveLoop l.group (Classes.representative l.group c)) :=
    (primitiveLoop_unorientedFreelyHomotopic_iff l.group u _).mpr
      (hcEq.trans (Classes.class_representative l.group c).symm)
  have hRaw := mapLoop_unoriented E (unorientedFreelyHomotopic_trans _ _ _ hu hOld)
  have hFrontier : mapLoop E (NeighborhoodData.frontierLoop N D (cycleClosedLoop N D.rotation C j)) =
      frontierCycle B N' D' C j' := by
    apply ClosedLoop.ext_map
    ext t
    rfl
  rw [source_primitiveLoop_eq B hc l γ,hFrontier] at hRaw
  have hγpositive : (WP.External.ShortLoopStraighteningGeometry.primitiveLoop B γ).PositiveHomotopyLength := by
    rw [←source_primitiveLoop_eq B hc l γ]
    exact (mapLoop_positiveHomotopyLength_iff E _).mpr (primitiveLoop_positiveHomotopyLength l.group u)
  have hPositive : (frontierCycle B N' D' C j').PositiveHomotopyLength :=
    positiveHomotopyLength_of_unorientedFreelyHomotopic _ _ hγpositive hRaw
  let k : EssentialCycle B N' D' C := ⟨j',hPositive⟩
  change γ ∈ Finset.univ.image
    (straightenedLoop B hc H (essentialFrontier B N' D' C)
      (essentialFrontier_simple B N' D' C) (essentialFrontier_positive B N' D' C))
  apply Finset.mem_image.mpr
  refine ⟨k,Finset.mem_univ _,?_⟩
  have hK := straightenedLoop_class B hc H (essentialFrontier B N' D' C)
    (essentialFrontier_simple B N' D' C) (essentialFrontier_positive B N' D' C) k
  exact ((H).class_eq _ _).mp (ClosedLoop.unoriented_trans hK (ClosedLoop.unoriented_symm hRaw))

/-- On the same surface the old waist is among the essential straightened
curves. Removing the full original cut leaves at most two distinct new
cuffs, with length at most one old waist length plus twice the arc length. -/
theorem moving_edge_returning_arc_at_most_two_new_cuffs_with_cells_in
    (F : Finset (Classes.Primitive l.group))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (z : ℍ) (hz : z ∈ cutOpen l.group F)
    (c : Classes.Primitive l.group) (hcF : c ∈ F) (δ : l.group)
    (hFront : axisLift l.group c δ ⊆ frontier (pieceDomain l.group F z))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection l.group ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection l.group (a 0) ∈ Classes.trace l.group c)
    (h₁ : OrbitSurface.projection l.group (a ℓ) ∈ Classes.trace l.group c)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection l.group (a t) ∉
      Classes.trace l.group c ∪ ambientComponentImage l.group F z)
    (U : Set (OrbitSurface l.group)) (hU : IsOpen U)
    (hSub : Classes.trace l.group c ∪ (OrbitSurface.projection l.group ∘ a) '' Icc 0 ℓ ⊆ U) :
    let γ := (primitiveEquiv B.surface hc B.curves l).symm c
    ∃ (N : EmbeddedNetwork.{u,0} B.surface.Point) (D : NeighborhoodData N),
      N.support = B.curves.trace γ ∪ (B.surface.project ∘ a) '' Icc 0 ℓ ∧
      D.region ⊆ (sourceIsometry B.surface hc l) '' U ∧
      WP.V5.Stage1.StrongTrace.SpineCollars D ∧ N.vertices.card = 2 ∧ Nat.card N.Edge = 3 ∧
      let J := essentialGeodesics B N D C hc H
      let newCuffs := J \ (F.map (primitiveEquiv B.surface hc B.curves l).symm.toEmbedding)
      γ ∈ J ∧ newCuffs.card ≤ 2 ∧
      (∑ d ∈ newCuffs, B.curves.length d) ≤ B.curves.length γ+2*ℓ ∧
      (∀ d ∈ newCuffs, SimpleTrace B d ∧ Disjoint (B.curves.trace d) (B.curves.trace γ)) ∧
      ∀ d ∈ newCuffs, ∀ e ∈ newCuffs, d ≠ e → Disjoint (B.curves.trace d) (B.curves.trace e) := by
  let e := primitiveEquiv B.surface hc B.curves l
  let γ := e.symm c
  let E := sourceIsometry B.surface hc l
  have hγtrace : E '' Classes.trace l.group c = B.curves.trace γ := by
    have h := primitiveEquiv_trace B.surface hc B.curves l γ
    exact (congrArg (fun d => E '' Classes.trace l.group d) (e.apply_symm_apply c).symm).trans h
  have hγlen : Classes.length l.group c = B.curves.length γ := by
    have h := primitiveEquiv_length B.surface hc B.curves l γ
    exact (congrArg (Classes.length l.group) (e.apply_symm_apply c).symm).trans h
  obtain ⟨N,D,j,hN,hDU,hC,hV,hE,hCount,hWidth,hOld⟩ :=
    moving_edge_returning_arc_old_waist_cycle_with_cells_in l.group F hs hd z hz c hcF δ hFront a ha ℓ hℓ hArc h₀ h₁ hAway U hU hSub
  let N' := mapNetwork E N
  let D' := mapNeighborhood E N D
  let J := essentialGeodesics B N' D' C hc H
  let newCuffs := J \ (F.map e.symm.toEmbedding)
  have hN' : N'.support = B.curves.trace γ ∪ (B.surface.project ∘ a) '' Icc 0 ℓ := by
    rw [mapNetwork_support,hN,Set.image_union,hγtrace,Set.image_image]
    congr 2
  have hMem : γ ∈ J := moving_edge_source_essential_member B hc l N D j c hOld
  have hSub : newCuffs ⊆ J.erase γ := by
    intro d hd
    obtain ⟨hdJ,hdF⟩ := Finset.mem_sdiff.mp hd
    refine Finset.mem_erase.mpr ⟨?_,hdJ⟩
    intro he
    exact hdF (he ▸ Finset.mem_map.mpr ⟨c,hcF,rfl⟩)
  have hV' : N'.vertices.card = 2 := by
    change (N.vertices.image E).card = 2
    rwa [Finset.card_image_of_injective _ E.injective]
  refine ⟨N',D',hN',image_mono hDU,WP.V5.Stage1.StrongTrace.map_spineCollars E N D hC,
    hV',hE,hMem,?_,?_,?_,?_⟩
  · have h : J.card ≤ 3 := calc
      _ ≤ Fintype.card (EssentialCycle B N' D' C) :=
        straightenedBoundary_card_le B hc H (essentialFrontier B N' D' C)
          (essentialFrontier_simple B N' D' C) (essentialFrontier_positive B N' D' C)
      _ ≤ Fintype.card (D'.rotation.BoundaryCycle N') :=
        Fintype.card_le_of_injective (fun d : EssentialCycle B N' D' C => d.val) Subtype.val_injective
      _ ≤ 3 := hCount
    have hRemoved := Finset.card_erase_add_one hMem
    change newCuffs.card ≤ 2
    have hSubCard := Finset.card_le_card hSub
    omega
  · have hLen := essentialGeodesics_length_le B N' D' C hc H
    have hWalk := D.rotation.sum_boundary_weights N (fun s => N.finish s - N.start s)
    have hJ : (∑ d ∈ J, B.curves.length d) ≤ 2*(B.curves.length γ+ℓ) := by
      rw [hγlen] at hWidth
      exact hLen.trans_eq (hWalk.symm.trans hWidth)
    have hRemoved := Finset.sum_erase_add J (fun d => B.curves.length d) hMem
    have hSubLen : (∑ d ∈ newCuffs, B.curves.length d) ≤ (∑ d ∈ J.erase γ, B.curves.length d) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun d _ _ => (B.curves.representative d).period_pos.le)
    change (∑ d ∈ newCuffs, B.curves.length d) ≤ B.curves.length γ+2*ℓ
    exact hSubLen.trans (by linarith only [hRemoved,hJ])
  · intro d hd
    obtain ⟨hdγ,hdJ⟩ := Finset.mem_erase.mp (hSub hd)
    have hsγ := (WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_simple_iff B.surface hc B.curves l γ).mpr
      (by simpa only [show (primitiveEquiv B.surface hc B.curves l) γ = c from e.apply_symm_apply c]
        using hs c hcF)
    have h := essentialGeodesics_edge_or_disjoint B N' D' C hc H hsγ
      (hN'.symm ▸ subset_union_left) hdJ
    exact ⟨essentialGeodesics_simple B N' D' C hc H hdJ,
      (h.resolve_left (Ne.symm hdγ)).symm⟩
  · intro d hd f hf hne
    exact essentialGeodesics_disjoint B N' D' C hc H
      (Finset.mem_of_mem_erase (hSub hd)) (Finset.mem_of_mem_erase (hSub hf)) hne

/-- The original returning cuff count and length budget. -/
theorem moving_edge_returning_arc_at_most_two_new_cuffs_in
    (F : Finset (Classes.Primitive l.group))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (z : ℍ) (hz : z ∈ cutOpen l.group F)
    (c : Classes.Primitive l.group) (hcF : c ∈ F) (δ : l.group)
    (hFront : axisLift l.group c δ ⊆ frontier (pieceDomain l.group F z))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection l.group ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection l.group (a 0) ∈ Classes.trace l.group c)
    (h₁ : OrbitSurface.projection l.group (a ℓ) ∈ Classes.trace l.group c)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection l.group (a t) ∉
      Classes.trace l.group c ∪ ambientComponentImage l.group F z)
    (U : Set (OrbitSurface l.group)) (hU : IsOpen U)
    (hSub : Classes.trace l.group c ∪ (OrbitSurface.projection l.group ∘ a) '' Icc 0 ℓ ⊆ U) :
    let γ := (primitiveEquiv B.surface hc B.curves l).symm c
    ∃ (N : EmbeddedNetwork.{u,0} B.surface.Point) (D : NeighborhoodData N),
      N.support = B.curves.trace γ ∪ (B.surface.project ∘ a) '' Icc 0 ℓ ∧
      D.region ⊆ (sourceIsometry B.surface hc l) '' U ∧
      let J := essentialGeodesics B N D C hc H
      let newCuffs := J \ (F.map (primitiveEquiv B.surface hc B.curves l).symm.toEmbedding)
      γ ∈ J ∧ newCuffs.card ≤ 2 ∧
      (∑ d ∈ newCuffs, B.curves.length d) ≤ B.curves.length γ+2*ℓ ∧
      (∀ d ∈ newCuffs, SimpleTrace B d ∧ Disjoint (B.curves.trace d) (B.curves.trace γ)) ∧
      ∀ d ∈ newCuffs, ∀ e ∈ newCuffs, d ≠ e → Disjoint (B.curves.trace d) (B.curves.trace e) := by
  obtain ⟨N,D,hN,hDU,_,_,_,hMem,hCount,hLength,hSimple,hDis⟩ :=
    moving_edge_returning_arc_at_most_two_new_cuffs_with_cells_in B hc l F hs hd z hz c hcF δ hFront
      a ha ℓ hℓ hArc h₀ h₁ hAway U hU hSub
  exact ⟨N,D,hN,hDU,hMem,hCount,hLength,hSimple,hDis⟩


/-- The exact returning-cuff estimate with no neighborhood restriction. -/
theorem moving_edge_returning_arc_at_most_two_new_cuffs
    (F : Finset (Classes.Primitive l.group))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (z : ℍ) (hz : z ∈ cutOpen l.group F)
    (c : Classes.Primitive l.group) (hcF : c ∈ F) (δ : l.group)
    (hFront : axisLift l.group c δ ⊆ frontier (pieceDomain l.group F z))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection l.group ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection l.group (a 0) ∈ Classes.trace l.group c)
    (h₁ : OrbitSurface.projection l.group (a ℓ) ∈ Classes.trace l.group c)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection l.group (a t) ∉
      Classes.trace l.group c ∪ ambientComponentImage l.group F z) :
    let γ := (primitiveEquiv B.surface hc B.curves l).symm c
    ∃ (N : EmbeddedNetwork.{u,0} B.surface.Point) (D : NeighborhoodData N),
      N.support = B.curves.trace γ ∪ (B.surface.project ∘ a) '' Icc 0 ℓ ∧
      let J := essentialGeodesics B N D C hc H
      let newCuffs := J \ (F.map (primitiveEquiv B.surface hc B.curves l).symm.toEmbedding)
      γ ∈ J ∧ newCuffs.card ≤ 2 ∧
      (∑ d ∈ newCuffs, B.curves.length d) ≤ B.curves.length γ+2*ℓ ∧
      (∀ d ∈ newCuffs, SimpleTrace B d ∧ Disjoint (B.curves.trace d) (B.curves.trace γ)) ∧
      ∀ d ∈ newCuffs, ∀ e ∈ newCuffs, d ≠ e → Disjoint (B.curves.trace d) (B.curves.trace e) := by
  dsimp only
  obtain ⟨N,D,hN,_hRegion,hOld,hCount,hLength,hSimple,hDisjoint⟩ :=
    moving_edge_returning_arc_at_most_two_new_cuffs_in B hc l F hs hd z hz c hcF δ hFront
      a ha ℓ hℓ hArc h₀ h₁ hAway univ isOpen_univ (Set.subset_univ _)
  exact ⟨N,D,hN,hOld,hCount,hLength,hSimple,hDisjoint⟩

end WP.V5.Stage1.LeafNeighborhood
