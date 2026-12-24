import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeReturningCuffs
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspSeparation
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Trace

/-! The new cuffs of the original returning witness can be cut together
with every other marked waist on the very same original quotient. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP.Critical.ShortConfiguration WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.NeighborhoodTransport WP.V5.Stage1.SourceLoops

theorem essentialGeodesics_disjoint_of_avoiding_region (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (H : LoopStraighteningClassics B hc)
    (N : EmbeddedNetwork.{u,0} B.surface.Point) (D : NeighborhoodData N)
    (CY : WP.External.FiniteCyclicIntervalGeometry.Classics)
    {c d : B.curves.Primitive} (hcSimple : SimpleTrace B c)
    (hRegion : Disjoint (B.curves.trace c) D.region)
    (hdMem : d ∈ essentialGeodesics B N D CY hc H) :
    c = d ∨ Disjoint (B.curves.trace c) (B.curves.trace d) := by
  obtain ⟨i,_,he⟩ := Finset.mem_image.mp hdMem
  have hp : (primitiveLoop B d).UnorientedFreelyHomotopic (essentialFrontier B N D CY i) := by
    simpa only [he] using straightenedLoop_class B hc H (essentialFrontier B N D CY)
      (essentialFrontier_simple B N D CY) (essentialFrontier_positive B N D CY) i
  have hSub : (essentialFrontier B N D CY i).trace ⊆ D.region := by
    rintro _ ⟨t,rfl⟩
    exact (D.boundaryHomeo ((cycleClosedLoop N D.rotation CY i.val).map t)).val.property
  apply H.disjoint_representatives c d (primitiveLoop B c) (essentialFrontier B N D CY i)
    (primitiveLoop_simple B c hcSimple) (essentialFrontier_simple B N D CY i)
    (ClosedLoop.unoriented_refl _) hp
  rw [primitiveLoop_trace]
  exact hRegion.mono_right hSub

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance movingAugmentedCutDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance movingAugmentedCutFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

/-- Beyond the length and count bounds, the actual returning witness gives
a single legitimate simple disjoint cutting family with every old waist.
The arc is in the original complement between its marked endpoints. -/
theorem moving_edge_returning_augmented_cut_with_cells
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
    (hArcCut : ∀ t ∈ Ioo 0 ℓ, a t ∈ cutOpen l.group F)
    (hOutside : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection l.group (a t) ∉ ambientComponentImage l.group F z) :
    let e := primitiveEquiv B.surface hc B.curves l
    let O := F.map e.symm.toEmbedding
    let γ := e.symm c
    ∃ (N : EmbeddedNetwork.{u,0} B.surface.Point) (D : NeighborhoodData N),
      N.support = B.curves.trace γ ∪ (B.surface.project ∘ a) '' Icc 0 ℓ ∧
      WP.V5.Stage1.StrongTrace.SpineCollars D ∧ N.vertices.card = 2 ∧ Nat.card N.Edge = 3 ∧
      let J := essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics hc (sourceLoopStraightening B hc l)
      let W := J \ O
      γ ∈ J ∧ W.card ≤ 2 ∧
      (∑ d ∈ W, B.curves.length d) ≤ B.curves.length γ + 2*ℓ ∧
      (∀ d ∈ O ∪ W, SimpleTrace B d) ∧
      (∀ d ∈ O ∪ W, ∀ f ∈ O ∪ W, d ≠ f → Disjoint (B.curves.trace d) (B.curves.trace f)) := by
  let e := primitiveEquiv B.surface hc B.curves l
  let E := sourceIsometry B.surface hc l
  let CY := WP.Topology.FiniteCyclicInterval.classics
  let H := sourceLoopStraightening B hc l
  let γ := e.symm c
  let O := F.map e.symm.toEmbedding
  let U := (cutTrace l.group (F.erase c))ᶜ
  have hU : IsOpen U := (cutTrace_compact l.group (F.erase c)).isClosed.isOpen_compl
  have hTraceC : Classes.trace l.group c ⊆ U := by
    intro p hp
    rintro ⟨d,hdF,hdp⟩
    obtain ⟨hne,hdF⟩ := Finset.mem_erase.mp hdF
    exact (hd c hcF d hdF (Ne.symm hne)).le_bot ⟨hp,hdp⟩
  have hSub : Classes.trace l.group c ∪ (OrbitSurface.projection l.group ∘ a) '' Icc 0 ℓ ⊆ U := by
    rintro p (hp | ⟨t,ht,rfl⟩)
    · exact hTraceC hp
    · by_cases ht₀ : t = 0
      · subst t
        exact hTraceC h₀
      by_cases ht₁ : t = ℓ
      · subst t
        exact hTraceC h₁
      rintro ⟨d,hdF,hp⟩
      exact hArcCut t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀),lt_of_le_of_ne ht.2 ht₁⟩
        ⟨d,Finset.mem_of_mem_erase hdF,hp⟩
  have ha' (t : ℝ) (ht : t ∈ Ioo 0 ℓ) : OrbitSurface.projection l.group (a t) ∉
      Classes.trace l.group c ∪ ambientComponentImage l.group F z := by
    rintro (he | he)
    · exact hArcCut t ht ⟨c,hcF,he⟩
    · exact hOutside t ht he
  obtain ⟨N,D,hN,hD,hC,hV,hE,hOld,hCount,hLength,hSimple,hNew⟩ :=
    moving_edge_returning_arc_at_most_two_new_cuffs_with_cells_in B hc l F hs hd z hz c hcF δ hFront
      a ha ℓ hℓ hArc h₀ h₁ ha' U hU hSub
  let J := essentialGeodesics B N D CY hc H
  let W := J \ O
  have hOldSimple (d : B.curves.Primitive) (hdO : d ∈ O) : SimpleTrace B d := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hdO
    exact (WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_simple_iff B.surface hc B.curves l (e.symm u)).mpr
      (by simpa only [show primitiveEquiv B.surface hc B.curves l (e.symm u) = u from e.apply_symm_apply u]
        using hs u hu)
  have hCross (d : B.curves.Primitive) (hdO : d ∈ O)
      (f : B.curves.Primitive) (hfW : f ∈ W) : Disjoint (B.curves.trace d) (B.curves.trace f) := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hdO
    have hNe : e.symm u ≠ f := by
      intro he
      exact (Finset.mem_sdiff.mp hfW).2 (he ▸ hdO)
    by_cases he : u = c
    · subst u
      exact (hSimple f hfW).2.symm
    · have hTr := primitiveEquiv_trace B.surface hc B.curves l (e.symm u)
      rw [show primitiveEquiv B.surface hc B.curves l (e.symm u) = u from e.apply_symm_apply u] at hTr
      have hAvoid : Disjoint (B.curves.trace (e.symm u)) D.region := by
        rw [←hTr]
        apply (disjoint_image_of_injective E.injective _).mono_right hD
        exact Set.disjoint_left.mpr (fun p hp hu' => hu' ⟨u,Finset.mem_erase.mpr ⟨he,hu⟩,hp⟩)
      exact (essentialGeodesics_disjoint_of_avoiding_region B hc H N D CY
        (hOldSimple _ hdO) hAvoid (Finset.mem_sdiff.mp hfW).1).resolve_left hNe
  refine ⟨N,D,hN,hC,hV,hE,hOld,hCount,hLength,?_,?_⟩
  · intro d h
    obtain h | h := Finset.mem_union.mp h
    · exact hOldSimple d h
    · exact (hSimple d h).1
  · intro d hd' f hf hne
    obtain hd' | hd' := Finset.mem_union.mp hd'
    · obtain hf | hf := Finset.mem_union.mp hf
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hd'
        obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hf
        exact (WP.V5.Stage1.PrimitiveTransport.primitiveEquiv_disjoint_iff B.surface hc B.curves l
          (e.symm u) (e.symm v)).mp (by
            simpa only [show primitiveEquiv B.surface hc B.curves l (e.symm u) = u from e.apply_symm_apply u,
              show primitiveEquiv B.surface hc B.curves l (e.symm v) = v from e.apply_symm_apply v]
              using hd u hu v hv (fun h => hne (congrArg e.symm h)))
      · exact hCross d hd' f hf
    · obtain hf | hf := Finset.mem_union.mp hf
      · exact (hCross f hf d hd').symm
      · exact hNew d hd' f hf hne

/-- The original returning augmentation statement, without the supplementary cell data. -/
theorem moving_edge_returning_augmented_cut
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
    (hArcCut : ∀ t ∈ Ioo 0 ℓ, a t ∈ cutOpen l.group F)
    (hOutside : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection l.group (a t) ∉ ambientComponentImage l.group F z) :
    let e := primitiveEquiv B.surface hc B.curves l
    let O := F.map e.symm.toEmbedding
    let γ := e.symm c
    ∃ (N : EmbeddedNetwork.{u,0} B.surface.Point) (D : NeighborhoodData N),
      N.support = B.curves.trace γ ∪ (B.surface.project ∘ a) '' Icc 0 ℓ ∧
      let J := essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics hc (sourceLoopStraightening B hc l)
      let W := J \ O
      γ ∈ J ∧ W.card ≤ 2 ∧
      (∑ d ∈ W, B.curves.length d) ≤ B.curves.length γ + 2*ℓ ∧
      (∀ d ∈ O ∪ W, SimpleTrace B d) ∧
      (∀ d ∈ O ∪ W, ∀ f ∈ O ∪ W, d ≠ f → Disjoint (B.curves.trace d) (B.curves.trace f)) := by
  obtain ⟨N,D,hN,_,_,_,hI,hCount,hLength,hSimple,hDis⟩ :=
    moving_edge_returning_augmented_cut_with_cells B hc l F hs hd z hz c hcF δ hFront
      a ha ℓ hℓ hArc h₀ h₁ hArcCut hOutside
  exact ⟨N,D,hN,hI,hCount,hLength,hSimple,hDis⟩


end WP.V5.Stage1.LeafNeighborhood
