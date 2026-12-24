import Papers.WP.Proof.Geometry.ActualStrongTraceCollars.Collars
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeConnectingOldWaists
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeReturningCuffs

/-! Straightening the actual connecting neighborhood retains both old labels. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP.Critical.ShortConfiguration WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.NeighborhoodTransport WP.V5.Stage1.SourceLoops
open scoped UpperHalfPlane MatrixGroups Classical

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))

local notation "C" => WP.Topology.FiniteCyclicInterval.classics
local notation "H" => sourceLoopStraightening B hc l
local instance movingConnectingCuffDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance movingConnectingCuffFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

/-- Both old waists enter the actual straightened family. After removal
of the original cut there is at most one new simple geodesic cuff. -/
theorem moving_edge_connecting_arc_at_most_one_new_cuff_with_cells_in
    (F : Finset (Classes.Primitive l.group))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (c d : Classes.Primitive l.group) (hcF : c ∈ F) (hdF : d ∈ F) (hcd : c ≠ d)
    (z w : ℍ) (hz : z ∈ cutOpen l.group F) (hw : w ∈ cutOpen l.group F)
    (δ ε : l.group)
    (hFrontC : axisLift l.group c δ ⊆ frontier (pieceDomain l.group F z))
    (hFrontD : axisLift l.group d ε ⊆ frontier (pieceDomain l.group F w))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection l.group ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection l.group (a 0) ∈ Classes.trace l.group c)
    (h₁ : OrbitSurface.projection l.group (a ℓ) ∈ Classes.trace l.group d)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection l.group (a t) ∉
      (Classes.trace l.group c ∪ Classes.trace l.group d) ∪
      (ambientComponentImage l.group F z ∪ ambientComponentImage l.group F w))
    (U : Set (OrbitSurface l.group)) (hU : IsOpen U)
    (hSub : Classes.trace l.group c ∪ Classes.trace l.group d ∪
      (OrbitSurface.projection l.group ∘ a) '' Icc 0 ℓ ⊆ U) :
    let e := primitiveEquiv B.surface hc B.curves l
    let γ := e.symm c
    let η := e.symm d
    ∃ (N : EmbeddedNetwork.{u,0} B.surface.Point) (D : NeighborhoodData N),
      N.support = B.curves.trace γ ∪ B.curves.trace η ∪ (B.surface.project ∘ a) '' Icc 0 ℓ ∧
      D.region ⊆ (sourceIsometry B.surface hc l) '' U ∧
      WP.V5.Stage1.StrongTrace.SpineCollars D ∧ N.vertices.card = 2 ∧ Nat.card N.Edge = 3 ∧
      let J := essentialGeodesics B N D C hc H
      let newCuffs := J \ (F.map e.symm.toEmbedding)
      γ ∈ J ∧ η ∈ J ∧ newCuffs.card ≤ 1 ∧
      (∑ s ∈ newCuffs, B.curves.length s) ≤ B.curves.length γ+B.curves.length η+2*ℓ ∧
      (∀ s ∈ newCuffs, SimpleTrace B s ∧ Disjoint (B.curves.trace s) (B.curves.trace γ) ∧
        Disjoint (B.curves.trace s) (B.curves.trace η)) := by
  let e := primitiveEquiv B.surface hc B.curves l
  let γ := e.symm c
  let η := e.symm d
  let E := sourceIsometry B.surface hc l
  have hTrace (s : Classes.Primitive l.group) : E '' Classes.trace l.group s = B.curves.trace (e.symm s) :=
    (congrArg (fun j => E '' Classes.trace l.group j) (e.apply_symm_apply s).symm).trans
      (primitiveEquiv_trace B.surface hc B.curves l (e.symm s))
  have hLength (s : Classes.Primitive l.group) : Classes.length l.group s = B.curves.length (e.symm s) :=
    (congrArg (Classes.length l.group) (e.apply_symm_apply s).symm).trans
      (primitiveEquiv_length B.surface hc B.curves l (e.symm s))
  have hSimple (s : Classes.Primitive l.group) (hsF : s ∈ F) : SimpleTrace B (e.symm s) :=
    (WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_simple_iff B.surface hc B.curves l (e.symm s)).mpr
      (by simpa only [show (primitiveEquiv B.surface hc B.curves l) (e.symm s) = s from e.apply_symm_apply s]
        using hs s hsF)
  obtain ⟨N,D,i,j,hN,hDU,hij,hRemain,hi,hj,hWidth,hC,hV,hE⟩ :=
    moving_edge_connecting_arc_old_waist_cycles_with_cells_in l.group F hs hd c d hcF hdF hcd z w hz hw δ ε
      hFrontC hFrontD a ha ℓ hℓ hArc h₀ h₁ hAway U hU hSub
  let N' := mapNetwork E N
  let D' := mapNeighborhood E N D
  let J := essentialGeodesics B N' D' C hc H
  let newCuffs := J \ (F.map e.symm.toEmbedding)
  have hN' : N'.support = B.curves.trace γ ∪ B.curves.trace η ∪ (B.surface.project ∘ a) '' Icc 0 ℓ := by
    rw [mapNetwork_support,hN,Set.image_union,Set.image_union,hTrace,hTrace,Set.image_image]
    congr 2
  have hMemγ : γ ∈ J := moving_edge_source_essential_member B hc l N D i c hi
  have hMemη : η ∈ J := moving_edge_source_essential_member B hc l N D j d hj
  have hNe : η ≠ γ := fun he => hcd (e.symm.injective he.symm)
  have hOld : η ∈ J.erase γ := Finset.mem_erase.mpr ⟨hNe,hMemη⟩
  have hNewSubset : newCuffs ⊆ (J.erase γ).erase η := by
    intro s hs'
    obtain ⟨hJ,hF⟩ := Finset.mem_sdiff.mp hs'
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_erase.mpr ⟨?_,hJ⟩⟩
    · intro he
      exact hF (he ▸ Finset.mem_map.mpr ⟨d,hdF,rfl⟩)
    · intro he
      exact hF (he ▸ Finset.mem_map.mpr ⟨c,hcF,rfl⟩)
  have hV' : N'.vertices.card = 2 := by
    change (N.vertices.image E).card = 2
    rwa [Finset.card_image_of_injective _ E.injective]
  refine ⟨N',D',hN',image_mono hDU,WP.V5.Stage1.StrongTrace.map_spineCollars E N D hC,
    hV',hE,hMemγ,hMemη,?_,?_,?_⟩
  · have hI := Finset.card_erase_add_one (Finset.mem_univ i)
    have hJ := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm hij,Finset.mem_univ j⟩)
    rw [Finset.card_univ] at hI
    have hCount : Fintype.card (D'.rotation.BoundaryCycle N') ≤ 3 := by
      change Fintype.card (D.rotation.BoundaryCycle N) ≤ 3
      omega
    have hC : J.card ≤ 3 := calc
      _ ≤ Fintype.card (EssentialCycle B N' D' C) :=
        straightenedBoundary_card_le B hc H (essentialFrontier B N' D' C)
          (essentialFrontier_simple B N' D' C) (essentialFrontier_positive B N' D' C)
      _ ≤ Fintype.card (D'.rotation.BoundaryCycle N') :=
        Fintype.card_le_of_injective (fun s : EssentialCycle B N' D' C => s.val) Subtype.val_injective
      _ ≤ 3 := hCount
    have hγ := Finset.card_erase_add_one hMemγ
    have hη := Finset.card_erase_add_one hOld
    have hSubCard := Finset.card_le_card hNewSubset
    change newCuffs.card ≤ 1
    omega
  · have hLen := essentialGeodesics_length_le B N' D' C hc H
    have hWalk := D.rotation.sum_boundary_weights N (fun s => N.finish s - N.start s)
    have hJ : (∑ s ∈ J, B.curves.length s) ≤ 2*(B.curves.length γ+B.curves.length η+ℓ) := by
      rw [hLength,hLength] at hWidth
      exact hLen.trans_eq (hWalk.symm.trans hWidth)
    have hRemovedγ := Finset.sum_erase_add J (fun s => B.curves.length s) hMemγ
    have hRemovedη := Finset.sum_erase_add (J.erase γ) (fun s => B.curves.length s) hOld
    have hSubLen : (∑ s ∈ newCuffs, B.curves.length s) ≤
        (∑ s ∈ (J.erase γ).erase η, B.curves.length s) :=
      Finset.sum_le_sum_of_subset_of_nonneg hNewSubset (fun s _ _ => (B.curves.representative s).period_pos.le)
    change (∑ s ∈ newCuffs, B.curves.length s) ≤ B.curves.length γ+B.curves.length η+2*ℓ
    exact hSubLen.trans (by linarith only [hRemovedγ,hRemovedη,hJ])
  · intro s hs'
    obtain ⟨hη,hγ⟩ := Finset.mem_erase.mp (hNewSubset hs')
    obtain ⟨hγ',hJ⟩ := Finset.mem_erase.mp hγ
    have hC := essentialGeodesics_edge_or_disjoint B N' D' C hc H (hSimple c hcF)
      (hN'.symm ▸ subset_union_left.trans subset_union_left) hJ
    have hD := essentialGeodesics_edge_or_disjoint B N' D' C hc H (hSimple d hdF)
      (hN'.symm ▸ subset_union_right.trans subset_union_left) hJ
    exact ⟨essentialGeodesics_simple B N' D' C hc H hJ,
      (hC.resolve_left (Ne.symm hγ')).symm,(hD.resolve_left (Ne.symm hη)).symm⟩

/-- The original connecting cuff count and length budget. -/
theorem moving_edge_connecting_arc_at_most_one_new_cuff_in
    (F : Finset (Classes.Primitive l.group))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (c d : Classes.Primitive l.group) (hcF : c ∈ F) (hdF : d ∈ F) (hcd : c ≠ d)
    (z w : ℍ) (hz : z ∈ cutOpen l.group F) (hw : w ∈ cutOpen l.group F)
    (δ ε : l.group)
    (hFrontC : axisLift l.group c δ ⊆ frontier (pieceDomain l.group F z))
    (hFrontD : axisLift l.group d ε ⊆ frontier (pieceDomain l.group F w))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection l.group ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection l.group (a 0) ∈ Classes.trace l.group c)
    (h₁ : OrbitSurface.projection l.group (a ℓ) ∈ Classes.trace l.group d)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection l.group (a t) ∉
      (Classes.trace l.group c ∪ Classes.trace l.group d) ∪
      (ambientComponentImage l.group F z ∪ ambientComponentImage l.group F w))
    (U : Set (OrbitSurface l.group)) (hU : IsOpen U)
    (hSub : Classes.trace l.group c ∪ Classes.trace l.group d ∪
      (OrbitSurface.projection l.group ∘ a) '' Icc 0 ℓ ⊆ U) :
    let e := primitiveEquiv B.surface hc B.curves l
    let γ := e.symm c
    let η := e.symm d
    ∃ (N : EmbeddedNetwork.{u,0} B.surface.Point) (D : NeighborhoodData N),
      N.support = B.curves.trace γ ∪ B.curves.trace η ∪ (B.surface.project ∘ a) '' Icc 0 ℓ ∧
      D.region ⊆ (sourceIsometry B.surface hc l) '' U ∧
      let J := essentialGeodesics B N D C hc H
      let newCuffs := J \ (F.map e.symm.toEmbedding)
      γ ∈ J ∧ η ∈ J ∧ newCuffs.card ≤ 1 ∧
      (∑ s ∈ newCuffs, B.curves.length s) ≤ B.curves.length γ+B.curves.length η+2*ℓ ∧
      (∀ s ∈ newCuffs, SimpleTrace B s ∧ Disjoint (B.curves.trace s) (B.curves.trace γ) ∧
        Disjoint (B.curves.trace s) (B.curves.trace η)) := by
  obtain ⟨N,D,hN,hDU,_,_,_,hI,hJ,hCount,hLength,hSimple⟩ :=
    moving_edge_connecting_arc_at_most_one_new_cuff_with_cells_in B hc l F hs hd c d hcF hdF hcd
      z w hz hw δ ε hFrontC hFrontD a ha ℓ hℓ hArc h₀ h₁ hAway U hU hSub
  exact ⟨N,D,hN,hDU,hI,hJ,hCount,hLength,hSimple⟩


/-- Both old waists enter the actual straightened family. After removal
of the original cut there is at most one new simple geodesic cuff. -/
theorem moving_edge_connecting_arc_at_most_one_new_cuff
    (F : Finset (Classes.Primitive l.group))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (c d : Classes.Primitive l.group) (hcF : c ∈ F) (hdF : d ∈ F) (hcd : c ≠ d)
    (z w : ℍ) (hz : z ∈ cutOpen l.group F) (hw : w ∈ cutOpen l.group F)
    (δ ε : l.group)
    (hFrontC : axisLift l.group c δ ⊆ frontier (pieceDomain l.group F z))
    (hFrontD : axisLift l.group d ε ⊆ frontier (pieceDomain l.group F w))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection l.group ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection l.group (a 0) ∈ Classes.trace l.group c)
    (h₁ : OrbitSurface.projection l.group (a ℓ) ∈ Classes.trace l.group d)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection l.group (a t) ∉
      (Classes.trace l.group c ∪ Classes.trace l.group d) ∪
      (ambientComponentImage l.group F z ∪ ambientComponentImage l.group F w)) :
    let e := primitiveEquiv B.surface hc B.curves l
    let γ := e.symm c
    let η := e.symm d
    ∃ (N : EmbeddedNetwork.{u,0} B.surface.Point) (D : NeighborhoodData N),
      N.support = B.curves.trace γ ∪ B.curves.trace η ∪ (B.surface.project ∘ a) '' Icc 0 ℓ ∧
      let J := essentialGeodesics B N D C hc H
      let newCuffs := J \ (F.map e.symm.toEmbedding)
      γ ∈ J ∧ η ∈ J ∧ newCuffs.card ≤ 1 ∧
      (∑ s ∈ newCuffs, B.curves.length s) ≤ B.curves.length γ+B.curves.length η+2*ℓ ∧
      (∀ s ∈ newCuffs, SimpleTrace B s ∧ Disjoint (B.curves.trace s) (B.curves.trace γ) ∧
        Disjoint (B.curves.trace s) (B.curves.trace η)) := by
  obtain ⟨N,D,hN,_,hΓ,hΗ,hCount,hLen,hSimple⟩ :=
    moving_edge_connecting_arc_at_most_one_new_cuff_in B hc l F hs hd c d hcF hdF hcd
      z w hz hw δ ε hFrontC hFrontD a ha ℓ hℓ hArc h₀ h₁ hAway univ isOpen_univ
      (Set.subset_univ _)
  exact ⟨N,D,hN,hΓ,hΗ,hCount,hLen,hSimple⟩

end WP.V5.Stage1.LeafNeighborhood
