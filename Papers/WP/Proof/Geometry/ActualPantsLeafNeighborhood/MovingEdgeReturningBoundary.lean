import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeReturningSpine
import Papers.WP.Proof.Critical.ShortConfigurationRecordingEssentialBoundary
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Simple
import Papers.WP.Proof.Geometry.SourceLoopStraightening.Whole
import Papers.WP.Proof.Topology.FiniteCyclicInterval

/-! Straighten the essential boundary cycles of the genuine returning spine. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP.Critical.ShortConfiguration WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortRegularNeighborhoodGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.PrimitiveTransport WP.V5.Stage1.NeighborhoodTransport WP.V5.Stage1.SourceLoops
open scoped UpperHalfPlane MatrixGroups

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))

local notation "C" => WP.Topology.FiniteCyclicInterval.classics
local notation "H" => sourceLoopStraightening B hc l
local instance movingEdgeReturningDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance movingEdgeReturningFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

/-- The actual essential frontier of the returning waist spine straightens
to a mutually disjoint simple family with at most three distinct classes
and total length at most twice the waist plus arc length. The old waist
and peripheral incidences still have to be identified on the complement. -/
theorem moving_edge_returning_arc_straightened_boundary
    (γ : B.curves.Primitive) (hγ : SimpleTrace B γ)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (B.surface.project ∘ a) (Icc 0 ℓ))
    (h₀ : B.surface.project (a 0) ∈ B.curves.trace γ)
    (h₁ : B.surface.project (a ℓ) ∈ B.curves.trace γ)
    (hAway : ∀ t ∈ Ioo 0 ℓ, B.surface.project (a t) ∉ B.curves.trace γ) :
    ∃ (N : EmbeddedNetwork.{u,0} B.surface.Point) (D : NeighborhoodData N),
      N.support = B.curves.trace γ ∪ (B.surface.project ∘ a) '' Icc 0 ℓ ∧
      let J := essentialGeodesics B N D C hc H
      J.card ≤ 3 ∧ (∑ δ ∈ J, B.curves.length δ) ≤ 2*(B.curves.length γ+ℓ) ∧
        (∀ δ ∈ J, SimpleTrace B δ) ∧
        (∀ δ ∈ J, ∀ ω ∈ J, δ ≠ ω → Disjoint (B.curves.trace δ) (B.curves.trace ω)) ∧
        (∀ δ ∈ J, δ ≠ γ → Disjoint (B.curves.trace δ) (B.curves.trace γ)) := by
  let d := primitiveEquiv B.surface hc B.curves l γ
  let E := sourceIsometry B.surface hc l
  let q := OrbitSurface.projection l.group ∘ a
  have hProj : B.surface.project ∘ a = E ∘ q := by
    ext t
    exact (sourceIsometry_projection B.surface hc l (a t)).symm
  have hd : E '' Classes.trace l.group d = B.curves.trace γ :=
    primitiveEquiv_trace B.surface hc B.curves l γ
  have hlen : Classes.length l.group d = B.curves.length γ :=
    primitiveEquiv_length B.surface hc B.curves l γ
  have hmem (t : ℝ) : q t ∈ Classes.trace l.group d ↔ B.surface.project (a t) ∈ B.curves.trace γ := by
    change q t ∈ _ ↔ (B.surface.project ∘ a) t ∈ _
    rw [hProj, ←hd]
    exact E.injective.mem_set_image.symm
  have hQ : InjOn q (Icc 0 ℓ) := by
    rw [hProj] at hArc
    intro s hs t ht he
    exact hArc hs ht (congrArg E he)
  obtain ⟨N,D,hSupp,_hD,_hEdges,hCycles,hWidth⟩ :=
    moving_edge_returning_arc_neighborhood l.group d
      ((primitiveEquiv_simple_iff B.surface hc B.curves l γ).mp hγ)
      a ha ℓ hℓ hQ ((hmem 0).mpr h₀) ((hmem ℓ).mpr h₁)
      (fun t ht ht' => hAway t ht ((hmem t).mp ht')) univ isOpen_univ (Set.subset_univ _)
  let N' := mapNetwork E N
  let D' := mapNeighborhood E N D
  let J := essentialGeodesics B N' D' C hc H
  have hSupp' : N'.support = B.curves.trace γ ∪ (B.surface.project ∘ a) '' Icc 0 ℓ := by
    rw [mapNetwork_support, hSupp, Set.image_union, hd, Set.image_image]
    rw [hProj]
    rfl
  refine ⟨N',D',hSupp',?_⟩
  change J.card ≤ 3 ∧ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · calc
      _ ≤ Fintype.card (EssentialCycle B N' D' C) :=
        straightenedBoundary_card_le B hc H (essentialFrontier B N' D' C)
          (essentialFrontier_simple B N' D' C) (essentialFrontier_positive B N' D' C)
      _ ≤ Fintype.card (D'.rotation.BoundaryCycle N') :=
        Fintype.card_le_of_injective (fun c : EssentialCycle B N' D' C => c.val) Subtype.val_injective
      _ ≤ 3 := hCycles
  · have hLen := essentialGeodesics_length_le B N' D' C hc H
    have hWalk := D.rotation.sum_boundary_weights N (fun e => N.finish e - N.start e)
    rw [hlen] at hWidth
    exact hLen.trans_eq (hWalk.symm.trans hWidth)
  · intro δ hδ
    exact essentialGeodesics_simple B N' D' C hc H hδ
  · intro δ hδ ω hω hne
    exact essentialGeodesics_disjoint B N' D' C hc H hδ hω hne
  · intro δ hδ hne
    have h := essentialGeodesics_edge_or_disjoint B N' D' C hc H hγ
      (hSupp'.symm ▸ subset_union_left) hδ
    exact (h.resolve_left (Ne.symm hne)).symm

end WP.V5.Stage1.LeafNeighborhood
