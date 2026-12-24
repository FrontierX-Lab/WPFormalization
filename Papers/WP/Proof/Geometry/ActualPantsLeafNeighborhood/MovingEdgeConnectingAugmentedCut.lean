import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeConnectingCuff
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeAugmentedCut

/-! The new connecting cuff is compatible with the full original marked
cut on the same surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP.Critical.ShortConfiguration WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.NeighborhoodTransport WP.V5.Stage1.SourceLoops
open scoped UpperHalfPlane MatrixGroups Classical

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance connectingAugmentedCutDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance connectingAugmentedCutFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

/-- The original connecting arc permits an augmentation of the entire
old cut with at most one actual new simple cuff. The two marked lengths
and twice the connecting length are its total budget. -/
theorem moving_edge_connecting_arc_augmented_cut_with_cells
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
    (hArcCut : ∀ t ∈ Ioo 0 ℓ, a t ∈ cutOpen l.group F)
    (hOutside : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection l.group (a t) ∉
      ambientComponentImage l.group F z ∪ ambientComponentImage l.group F w) :
    let e := primitiveEquiv B.surface hc B.curves l
    let O := F.map e.symm.toEmbedding
    let γ := e.symm c
    let η := e.symm d
    ∃ (N : EmbeddedNetwork.{u,0} B.surface.Point) (D : NeighborhoodData N),
      N.support = B.curves.trace γ ∪ B.curves.trace η ∪ (B.surface.project ∘ a) '' Icc 0 ℓ ∧
      WP.V5.Stage1.StrongTrace.SpineCollars D ∧ N.vertices.card = 2 ∧ Nat.card N.Edge = 3 ∧
      let J := essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics hc (sourceLoopStraightening B hc l)
      let W := J \ O
      γ ∈ J ∧ η ∈ J ∧ W.card ≤ 1 ∧
      (∑ s ∈ W, B.curves.length s) ≤ B.curves.length γ+B.curves.length η+2*ℓ ∧
      (∀ s ∈ O ∪ W, SimpleTrace B s) ∧
      (∀ s ∈ O ∪ W, ∀ t ∈ O ∪ W, s ≠ t → Disjoint (B.curves.trace s) (B.curves.trace t)) := by
  let e := primitiveEquiv B.surface hc B.curves l
  let E := sourceIsometry B.surface hc l
  let CY := WP.Topology.FiniteCyclicInterval.classics
  let H := sourceLoopStraightening B hc l
  let O := F.map e.symm.toEmbedding
  let F' := (F.erase c).erase d
  let U := (cutTrace l.group F')ᶜ
  have hUF : IsOpen U := (cutTrace_compact l.group F').isClosed.isOpen_compl
  have hOldSubset (s : Classes.Primitive l.group) (hsF : s ∈ F) (hChoice : s=c ∨ s=d) :
      Classes.trace l.group s ⊆ U := by
    intro p hp
    rintro ⟨t,ht,hpt⟩
    obtain ⟨htd,ht⟩ := Finset.mem_erase.mp ht
    obtain ⟨htc,ht⟩ := Finset.mem_erase.mp ht
    have hne : s ≠ t := by
      rcases hChoice with rfl | rfl
      · exact htc.symm
      · exact htd.symm
    exact Set.disjoint_left.mp (hd s hsF t ht hne) hp hpt
  have hSupport : Classes.trace l.group c ∪ Classes.trace l.group d ∪
      (OrbitSurface.projection l.group ∘ a) '' Icc 0 ℓ ⊆ U := by
    rintro p ((hp | hp) | ⟨t,ht,rfl⟩)
    · exact hOldSubset c hcF (Or.inl rfl) hp
    · exact hOldSubset d hdF (Or.inr rfl) hp
    · by_cases ht₀ : t=0
      · subst t
        exact hOldSubset c hcF (Or.inl rfl) h₀
      by_cases ht₁ : t=ℓ
      · subst t
        exact hOldSubset d hdF (Or.inr rfl) h₁
      rintro ⟨s,hsF,hs⟩
      exact hArcCut t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀),lt_of_le_of_ne ht.2 ht₁⟩
        ⟨s,Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hsF),hs⟩
  have hAway (t : ℝ) (ht : t ∈ Ioo 0 ℓ) : OrbitSurface.projection l.group (a t) ∉
      (Classes.trace l.group c ∪ Classes.trace l.group d) ∪
      (ambientComponentImage l.group F z ∪ ambientComponentImage l.group F w) := by
    rintro ((h | h) | h)
    · exact hArcCut t ht ⟨c,hcF,h⟩
    · exact hArcCut t ht ⟨d,hdF,h⟩
    · exact hOutside t ht h
  obtain ⟨N,D,hN,hDU,hC,hV,hE,hΓ,hΗ,hCount,hLength,hNewSimple⟩ :=
    moving_edge_connecting_arc_at_most_one_new_cuff_with_cells_in B hc l F hs hd c d hcF hdF hcd z w hz hw δ ε
      hFrontC hFrontD a ha ℓ hℓ hArc h₀ h₁ hAway U hUF hSupport
  let J := essentialGeodesics B N D CY hc H
  let W := J \ O
  have hOldSimple (s : Classes.Primitive l.group) (hsF : s ∈ F) : SimpleTrace B (e.symm s) :=
    (WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_simple_iff B.surface hc B.curves l (e.symm s)).mpr
      (by simpa only [show primitiveEquiv B.surface hc B.curves l (e.symm s) = s from e.apply_symm_apply s]
        using hs s hsF)
  have hCross (s : Classes.Primitive l.group) (hsF : s ∈ F) (f : B.curves.Primitive) (hf : f ∈ W) :
      Disjoint (B.curves.trace (e.symm s)) (B.curves.trace f) := by
    by_cases hsc : s=c
    · subst s
      exact (hNewSimple f hf).2.1.symm
    by_cases hsd : s=d
    · subst s
      exact (hNewSimple f hf).2.2.symm
    have hNe : e.symm s ≠ f := by
      intro he
      exact (Finset.mem_sdiff.mp hf).2 (he ▸ Finset.mem_map.mpr ⟨s,hsF,rfl⟩)
    have hTr := primitiveEquiv_trace B.surface hc B.curves l (e.symm s)
    rw [show primitiveEquiv B.surface hc B.curves l (e.symm s) = s from e.apply_symm_apply s] at hTr
    have hs' : s ∈ F' := Finset.mem_erase.mpr ⟨hsd,Finset.mem_erase.mpr ⟨hsc,hsF⟩⟩
    have hAvoid : Disjoint (B.curves.trace (e.symm s)) D.region := by
      rw [←hTr]
      apply (disjoint_image_of_injective E.injective _).mono_right hDU
      exact Set.disjoint_left.mpr (fun p hp hu => hu ⟨s,hs',hp⟩)
    exact (essentialGeodesics_disjoint_of_avoiding_region B hc H N D CY
      (hOldSimple s hsF) hAvoid (Finset.mem_sdiff.mp hf).1).resolve_left hNe
  refine ⟨N,D,hN,hC,hV,hE,hΓ,hΗ,hCount,hLength,?_,?_⟩
  · intro s h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp h
      exact hOldSimple u hu
    · exact (hNewSimple s h).1
  · intro s hs' t ht' hne
    rcases Finset.mem_union.mp hs' with hs' | hs'
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hs'
      rcases Finset.mem_union.mp ht' with ht' | ht'
      · obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp ht'
        exact (WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_disjoint_iff B.surface hc B.curves l
          (e.symm u) (e.symm v)).mp (by
            simpa only [show primitiveEquiv B.surface hc B.curves l (e.symm u) = u from e.apply_symm_apply u,
              show primitiveEquiv B.surface hc B.curves l (e.symm v) = v from e.apply_symm_apply v]
              using hd u hu v hv (fun he => hne (congrArg e.symm he)))
      · exact hCross u hu t ht'
    · rcases Finset.mem_union.mp ht' with ht' | ht'
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ht'
        exact (hCross u hu s hs').symm
      · exact essentialGeodesics_disjoint B N D CY hc H
          (Finset.mem_sdiff.mp hs').1 (Finset.mem_sdiff.mp ht').1 hne

/-- The original connecting augmentation statement, without the supplementary cell data. -/
theorem moving_edge_connecting_arc_augmented_cut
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
    (hArcCut : ∀ t ∈ Ioo 0 ℓ, a t ∈ cutOpen l.group F)
    (hOutside : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection l.group (a t) ∉
      ambientComponentImage l.group F z ∪ ambientComponentImage l.group F w) :
    let e := primitiveEquiv B.surface hc B.curves l
    let O := F.map e.symm.toEmbedding
    let γ := e.symm c
    let η := e.symm d
    ∃ (N : EmbeddedNetwork.{u,0} B.surface.Point) (D : NeighborhoodData N),
      N.support = B.curves.trace γ ∪ B.curves.trace η ∪ (B.surface.project ∘ a) '' Icc 0 ℓ ∧
      let J := essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics hc (sourceLoopStraightening B hc l)
      let W := J \ O
      γ ∈ J ∧ η ∈ J ∧ W.card ≤ 1 ∧
      (∑ s ∈ W, B.curves.length s) ≤ B.curves.length γ+B.curves.length η+2*ℓ ∧
      (∀ s ∈ O ∪ W, SimpleTrace B s) ∧
      (∀ s ∈ O ∪ W, ∀ t ∈ O ∪ W, s ≠ t → Disjoint (B.curves.trace s) (B.curves.trace t)) := by
  obtain ⟨N,D,hN,_,_,_,hI,hJ,hCount,hLength,hSimple,hDis⟩ :=
    moving_edge_connecting_arc_augmented_cut_with_cells B hc l F hs hd c d hcF hdF hcd z w hz hw δ ε
      hFrontC hFrontD a ha ℓ hℓ hArc h₀ h₁ hArcCut hOutside
  exact ⟨N,D,hN,hI,hJ,hCount,hLength,hSimple,hDis⟩


end WP.V5.Stage1.LeafNeighborhood
