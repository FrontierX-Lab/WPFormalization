import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ReturningRegionMonodromy
import Papers.WP.Proof.Geometry.CarrierPrimitiveAxes.Noncyclic
import Papers.WP.Proof.Geometry.CarrierMonodromy.SubgroupCover
import Papers.WP.Proof.Local.CoreSL.TraceCut

/-! The initial and terminal points of the same original exterior arc
can be used interchangeably to establish its true noncyclic monodromy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

universe u v
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Stage1.LeafNeighborhood

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.External.HyperbolicPacking WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CarrierMonodromy WP.V5.Stage1.CyclicFaces

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (N : EmbeddedNetwork.{u,0} B.surface.Point)
  [PreconnectedSpace N.support]

local instance movingSpineNoncyclicDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance movingSpineNoncyclicFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
local notation "P" => primitiveEquiv B.surface hc B.curves l

/-- Both returning and connecting original spines generate a noncyclic
subgroup at every open-arc basepoint. The returning case uses two true axes
of that spine's lift, and the connecting case uses the two original
distinct primitive classes. -/
theorem moving_edge_spine_not_isCyclic
    (γ δ : B.curves.Primitive)
    (hγ : InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (P γ)).axis)
      (Ico 0 (Classes.length l.group (P γ))))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (h₀ : B.surface.project (a 0) ∈ B.curves.trace γ)
    (h₁ : B.surface.project (a ℓ) ∈ B.curves.trace δ)
    (hAway : ∀ t ∈ Ioo 0 ℓ, B.surface.project (a t) ∉ B.curves.trace γ)
    (hN : N.support = B.curves.trace γ ∪ B.curves.trace δ ∪ (B.surface.project ∘ a) '' Icc 0 ℓ)
    (t : ℝ) (ht : t ∈ Icc 0 ℓ) (hz : B.surface.project (a t) ∈ N.support) :
    ¬IsCyclic (carrierSubgroup B.surface hc l N.support (a t) hz) := by
  have hNon : ¬IsCyclic (carrierDeckGroup B.surface hc l N.support (a t) hz) := by
    by_cases hEq : γ = δ
    · subst δ
      let π := OrbitSurface.projection l.group
      let E := sourceIsometry B.surface hc l
      let U := E ⁻¹' N.support
      have h0' : π (a 0) ∈ Classes.trace l.group (P γ) :=
        (trace_mem_iff B.surface hc B.curves l γ (a 0)).mpr h₀
      have h1' : π (a ℓ) ∈ Classes.trace l.group (P γ) :=
        (trace_mem_iff B.surface hc B.curves l γ (a ℓ)).mpr h₁
      have hU : Classes.trace l.group (P γ) ∪ (π ∘ a) '' Icc 0 ℓ ⊆ U := by
        intro q hq
        change E q ∈ N.support
        rw [hN]
        rcases hq with h | ⟨s,hs,rfl⟩
        · have hp := mem_image_of_mem E h
          rw [primitiveEquiv_trace B.surface hc B.curves l γ] at hp
          exact Or.inl (Or.inl hp)
        · exact Or.inr ⟨s,hs,sourceIsometry_projection B.surface hc l (a s)⟩
      have hNt := moving_edge_returning_spine_deck_group_not_isCyclic l.group (P γ) hγ
        a ha ℓ hℓ h0' h1' (fun s hs hh =>
          hAway s hs ((trace_mem_iff B.surface hc B.curves l γ (a s)).mp hh)) U hU
      have hOpen0 : π (a 0) ∈ U := hU (Or.inl h0')
      have hOpenT : π (a t) ∈ U := hU (Or.inr ⟨t,ht,rfl⟩)
      have hW : a '' Icc 0 ℓ ⊆ π ⁻¹' U := by
        rintro _ ⟨s,hs,rfl⟩
        exact hU (Or.inr ⟨s,hs,rfl⟩)
      have hP : JoinedIn (π ⁻¹' U) (a 0) (a t) :=
        (((convex_Icc (0:ℝ) ℓ).isPathConnected ⟨0,le_rfl,hℓ.le⟩).image ha.continuous
          |>.joinedIn (a 0) ⟨0,⟨le_rfl,hℓ.le⟩,rfl⟩ (a t) ⟨t,ht,rfl⟩).mono hW
      have hC : pathComponentIn (π ⁻¹' U) (a 0) = pathComponentIn (π ⁻¹' U) (a t) := by
        ext w
        exact ⟨hP.symm.trans,hP.trans⟩
      have hGroup := (subregionDeckGroup_eq_path_stabilizer l.group U (a 0) hOpen0).trans
        ((congrArg (MulAction.stabilizer l.group) hC).trans
          (subregionDeckGroup_eq_path_stabilizer l.group U (a t) hOpenT).symm)
      rw [hGroup] at hNt
      have hPre : B.surface.project ⁻¹' N.support = π ⁻¹' U := by
        ext x
        change B.surface.project x ∈ N.support ↔ E (π x) ∈ N.support
        rw [sourceIsometry_projection B.surface hc l x]
      have hDeck : carrierDeckGroup B.surface hc l N.support (a t) hz =
          subregionDeckGroup l.group U (a t) hOpenT := by
        ext b
        rw [mem_carrierDeckGroup_iff_joinedIn,mem_subregionDeckGroup_iff_joinedIn,hPre]
      exact hDeck.symm ▸ hNt
    · apply CarrierAxes.carrierDeckGroup_not_isCyclic_of_two_classes B.surface hc B.curves l N (a t) hz γ δ hEq
      · rw [hN]
        exact subset_union_left.trans subset_union_left
      · rw [hN]
        exact subset_union_right.trans subset_union_left
  intro hC
  let : IsCyclic ((carrierDeckGroup B.surface hc l N.support (a t) hz).map l.group.subtype) := hC
  let e := Subgroup.equivMapOfInjective (carrierDeckGroup B.surface hc l N.support (a t) hz)
    l.group.subtype l.group.subtype_injective
  exact hNon (isCyclic_of_injective e.toMonoidHom e.injective)

end WP.V5.Stage1.LeafNeighborhood
