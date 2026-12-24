import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeWaistPushOff
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeSpineCollar
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgePrimitiveCircle
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeReturningSpine
import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements

/-! The original marked waist is a recognized essential cycle of the
returning regular neighborhood, on the same physical cut. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FreeLoops Axial
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.SupportRelativeCandidate
open scoped UpperHalfPlane MatrixGroups

local notation "C" => WP.Topology.FiniteCyclicInterval.classics

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A physical waist whose inward chamber avoids the entire spine is
recognized on the same regular neighborhood's actual boundary. -/
theorem moving_edge_old_waist_cycle_of_spine
    (F : Finset (Classes.Primitive Γ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (z : ℍ) (hz : z ∈ cutOpen Γ F) (c : Classes.Primitive Γ) (hc : c ∈ F) (δ : Γ)
    (hFront : axisLift Γ c δ ⊆ frontier (pieceDomain Γ F z))
    (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (D : NeighborhoodData N)
    (hCollar : NeighborhoodSpineCollars D) (hSub : Classes.trace Γ c ⊆ N.support)
    (hAvoid : Disjoint (ambientComponentImage Γ F z) N.support) :
    ∃ j : D.rotation.BoundaryCycle N,
      (FreeLoops.primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic
        (NeighborhoodData.frontierLoop N D (cycleClosedLoop N D.rotation C j)) := by
  obtain ⟨f,L,hL,hD,hTrace⟩ :=
    moving_edge_waist_inward_push_off Γ F hs hd z hz c hc δ hFront
      (interior D.region) isOpen_interior (hSub.trans D.support_interior)
  have hF : f.trace ⊆ D.region \ N.support := by
    intro p hp
    have h := hTrace hp
    exact ⟨interior_subset h.1, Set.disjoint_left.mp hAvoid h.2⟩
  obtain ⟨j,P,p,hFactor,hLoop⟩ := moving_edge_spine_collar_boundary_loop Γ N D hCollar f hF
  let u := Classes.representative Γ c
  let α := (deckEquiv Γ).symm u.deck
  let γ := cutLiftGenerator Γ c δ
  have hαEq : deckEquiv Γ α = u.deck := (deckEquiv Γ).apply_symm_apply _
  have hpα (b : Γ) (m : ℕ) (hm : 2 ≤ m) : b^m ≠ α := by
    intro he
    apply u.primitive (deckEquiv Γ b) m hm
    rw [←map_pow,he,hαEq]
  have hpγ : ∀ b : Γ, ∀ m : ℕ, 2 ≤ m → b^m ≠ γ := primitive_of_conjugate δ α hpα
  have hhα := representedAxis_hyperbolic Γ u α hαEq.symm
  have hhγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val| := by
    change 2 < |Matrix.trace ((δ : SL(2,ℝ)) * α * (δ : SL(2,ℝ))⁻¹).val|
    rwa [trace_conjugate]
  let u' := PrimitiveAxisBridge.primitiveAxis Γ γ hhγ hpγ
  have hConj : conjugateOrInverse u.deck u'.deck := by
    refine ⟨deckEquiv Γ δ,Or.inl ?_⟩
    change deckEquiv Γ (δ*α*δ⁻¹) = _
    rw [map_mul,map_mul,map_inv,hαEq]
  have hu := primitiveLoop_unorientedFreelyHomotopic_of_relation Γ u u' hConj
  have huf : (FreeLoops.primitiveLoop Γ u').FreelyHomotopic f := by
    obtain ⟨H⟩ := freelyHomotopic_primitiveLoop_of_lift Γ f L hL γ hD hhγ hpγ
    exact ⟨H.symm⟩
  have hj := moving_edge_primitive_through_circle Γ f L hL γ hD hpγ P p hFactor
  rw [hLoop] at hj
  exact ⟨j,
    unorientedFreelyHomotopic_trans _ f _ (unorientedFreelyHomotopic_trans_freelyHomotopic _ _ f hu huf) hj⟩

/-- The side of the neighborhood facing the marked pants has the same
unoriented free class as the original waist. Thus that boundary cycle
must straighten to the already existing cuff. -/
theorem moving_edge_returning_arc_old_waist_cycle_with_cells_in
    (F : Finset (Classes.Primitive Γ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (z : ℍ) (hz : z ∈ cutOpen Γ F)
    (c : Classes.Primitive Γ) (hc : c ∈ F) (δ : Γ)
    (hFront : axisLift Γ c δ ⊆ frontier (pieceDomain Γ F z))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection Γ (a 0) ∈ Classes.trace Γ c)
    (h₁ : OrbitSurface.projection Γ (a ℓ) ∈ Classes.trace Γ c)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉
      Classes.trace Γ c ∪ ambientComponentImage Γ F z)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U)
    (hSub : Classes.trace Γ c ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ⊆ U) :
    ∃ (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (D : NeighborhoodData N)
      (j : D.rotation.BoundaryCycle N),
      N.support = Classes.trace Γ c ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      D.region ⊆ U ∧ NeighborhoodSpineCollars D ∧
      N.vertices.card = 2 ∧ Nat.card N.Edge = 3 ∧ Fintype.card (D.rotation.BoundaryCycle N) ≤ 3 ∧
      (∑ q : D.rotation.BoundaryCycle N,
        ∑ d ∈ D.rotation.cycleDarts N q, (N.finish d.1 - N.start d.1)) =
        2*(Classes.length Γ c + ℓ) ∧
      (FreeLoops.primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic
        (NeighborhoodData.frontierLoop N D (cycleClosedLoop N D.rotation C j)) := by
  obtain ⟨N,D,hN,hDU,hCollar,hV,hE,hCycles,hWidth⟩ :=
    moving_edge_returning_arc_collared_neighborhood_with_cells Γ c (hs c hc) a ha ℓ hℓ hArc h₀ h₁
      (fun t ht h => hAway t ht (Or.inl h)) U hU hSub
  have hCutAvoid : Disjoint (ambientComponentImage Γ F z) (Classes.trace Γ c) := by
    refine Set.disjoint_left.mpr ?_
    rintro p ⟨x,hx,rfl⟩ hp
    exact cutComponent_subset Γ F z hx ⟨c,hc,hp⟩
  have hSupport : Disjoint (ambientComponentImage Γ F z) N.support := by
    refine Set.disjoint_left.mpr ?_
    intro p hComp he
    rw [hN] at he
    rcases he with hWaist | ⟨t,ht,rfl⟩
    · exact Set.disjoint_left.mp hCutAvoid hComp hWaist
    · by_cases ht₀ : t = 0
      · subst t
        exact Set.disjoint_left.mp hCutAvoid hComp h₀
      by_cases ht₁ : t = ℓ
      · subst t
        exact Set.disjoint_left.mp hCutAvoid hComp h₁
      exact hAway t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀),lt_of_le_of_ne ht.2 ht₁⟩ (Or.inr hComp)
  obtain ⟨j,hj⟩ := moving_edge_old_waist_cycle_of_spine Γ F hs hd z hz c hc δ hFront N D
    hCollar (hN.symm ▸ subset_union_left) hSupport
  exact ⟨N,D,j,hN,hDU,hCollar,hV,(Nat.card_eq_fintype_card.trans hE),hCycles,hWidth,hj⟩

/-- The old waist cycle and length information on the original returning neighborhood. -/
theorem moving_edge_returning_arc_old_waist_cycle_in
    (F : Finset (Classes.Primitive Γ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (z : ℍ) (hz : z ∈ cutOpen Γ F)
    (c : Classes.Primitive Γ) (hc : c ∈ F) (δ : Γ)
    (hFront : axisLift Γ c δ ⊆ frontier (pieceDomain Γ F z))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection Γ (a 0) ∈ Classes.trace Γ c)
    (h₁ : OrbitSurface.projection Γ (a ℓ) ∈ Classes.trace Γ c)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉
      Classes.trace Γ c ∪ ambientComponentImage Γ F z)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U)
    (hSub : Classes.trace Γ c ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ⊆ U) :
    ∃ (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (D : NeighborhoodData N)
      (j : D.rotation.BoundaryCycle N),
      N.support = Classes.trace Γ c ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      D.region ⊆ U ∧ Fintype.card (D.rotation.BoundaryCycle N) ≤ 3 ∧
      (∑ q : D.rotation.BoundaryCycle N,
        ∑ d ∈ D.rotation.cycleDarts N q, (N.finish d.1 - N.start d.1)) =
        2*(Classes.length Γ c + ℓ) ∧
      (FreeLoops.primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic
        (NeighborhoodData.frontierLoop N D (cycleClosedLoop N D.rotation C j)) := by
  obtain ⟨N,D,j,hN,hDU,_,_,_,hCycles,hWidth,hj⟩ :=
    moving_edge_returning_arc_old_waist_cycle_with_cells_in Γ F hs hd z hz c hc δ hFront
      a ha ℓ hℓ hArc h₀ h₁ hAway U hU hSub
  exact ⟨N,D,j,hN,hDU,hCycles,hWidth,hj⟩


/-- The relative construction with no additional neighborhood restriction. -/
theorem moving_edge_returning_arc_old_waist_cycle
    (F : Finset (Classes.Primitive Γ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (z : ℍ) (hz : z ∈ cutOpen Γ F)
    (c : Classes.Primitive Γ) (hc : c ∈ F) (δ : Γ)
    (hFront : axisLift Γ c δ ⊆ frontier (pieceDomain Γ F z))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection Γ (a 0) ∈ Classes.trace Γ c)
    (h₁ : OrbitSurface.projection Γ (a ℓ) ∈ Classes.trace Γ c)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉
      Classes.trace Γ c ∪ ambientComponentImage Γ F z) :
    ∃ (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (D : NeighborhoodData N)
      (j : D.rotation.BoundaryCycle N),
      N.support = Classes.trace Γ c ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      Fintype.card (D.rotation.BoundaryCycle N) ≤ 3 ∧
      (∑ q : D.rotation.BoundaryCycle N,
        ∑ d ∈ D.rotation.cycleDarts N q, (N.finish d.1 - N.start d.1)) =
        2*(Classes.length Γ c + ℓ) ∧
      (FreeLoops.primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic
        (NeighborhoodData.frontierLoop N D (cycleClosedLoop N D.rotation C j)) := by
  obtain ⟨N,D,j,hN,_hRegion,hCycles,hWidth,hj⟩ :=
    moving_edge_returning_arc_old_waist_cycle_in Γ F hs hd z hz c hc δ hFront a ha ℓ hℓ hArc h₀ h₁
      hAway univ isOpen_univ (Set.subset_univ _)
  exact ⟨N,D,j,hN,hCycles,hWidth,hj⟩

end WP.V5.Stage1.LeafNeighborhood
