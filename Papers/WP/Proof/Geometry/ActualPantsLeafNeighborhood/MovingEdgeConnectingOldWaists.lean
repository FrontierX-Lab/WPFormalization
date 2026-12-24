import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeOldWaist
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeConnectingSpine

/-! Both old waists persist as distinct cycles of the actual connecting
arc neighborhood on one and the same cut surface. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FreeLoops
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.SupportRelativeCandidate
open scoped UpperHalfPlane MatrixGroups Classical

local notation "C" => WP.Topology.FiniteCyclicInterval.classics

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Both designated old labels on a connecting arc thicken to distinct
actual frontier cycles in their original free classes. -/
theorem moving_edge_connecting_arc_old_waist_cycles_with_cells_in
    (F : Finset (Classes.Primitive Γ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (c d : Classes.Primitive Γ) (hcF : c ∈ F) (hdF : d ∈ F) (hcd : c ≠ d)
    (z w : ℍ) (hz : z ∈ cutOpen Γ F) (hw : w ∈ cutOpen Γ F)
    (δ ε : Γ)
    (hFrontC : axisLift Γ c δ ⊆ frontier (pieceDomain Γ F z))
    (hFrontD : axisLift Γ d ε ⊆ frontier (pieceDomain Γ F w))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection Γ (a 0) ∈ Classes.trace Γ c)
    (h₁ : OrbitSurface.projection Γ (a ℓ) ∈ Classes.trace Γ d)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉
      (Classes.trace Γ c ∪ Classes.trace Γ d) ∪
      (ambientComponentImage Γ F z ∪ ambientComponentImage Γ F w))
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U)
    (hSub : Classes.trace Γ c ∪ Classes.trace Γ d ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ⊆ U) :
    ∃ (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (D : NeighborhoodData N)
      (i j : D.rotation.BoundaryCycle N),
      N.support = Classes.trace Γ c ∪ Classes.trace Γ d ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      D.region ⊆ U ∧ i ≠ j ∧
      (((Finset.univ : Finset (D.rotation.BoundaryCycle N)).erase i).erase j).card ≤ 1 ∧
      (FreeLoops.primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic
          (NeighborhoodData.frontierLoop N D (cycleClosedLoop N D.rotation C i)) ∧
      (FreeLoops.primitiveLoop Γ (Classes.representative Γ d)).UnorientedFreelyHomotopic
          (NeighborhoodData.frontierLoop N D (cycleClosedLoop N D.rotation C j)) ∧
      (∑ q : D.rotation.BoundaryCycle N,
        ∑ t ∈ D.rotation.cycleDarts N q, (N.finish t.1 - N.start t.1)) =
        2*(Classes.length Γ c + Classes.length Γ d + ℓ) ∧
      NeighborhoodSpineCollars D ∧
      N.vertices.card = 2 ∧ Nat.card N.Edge = 3 := by
  obtain ⟨N,D,hN,hDU,hCollars,hCount,hWidth,hV,hE⟩ := moving_edge_connecting_arc_collared_neighborhood_with_cells Γ
    c d (hs c hcF) (hs d hdF) (hd c hcF d hdF hcd) a ha ℓ hℓ hArc h₀ h₁
    (fun t ht h => hAway t ht (Or.inl h)) U hU hSub
  have hCutAvoid (x : ℍ) (u : Classes.Primitive Γ) (hu : u ∈ F) :
      Disjoint (ambientComponentImage Γ F x) (Classes.trace Γ u) := by
    refine Set.disjoint_left.mpr ?_
    rintro p ⟨y,hy,rfl⟩ hp
    exact cutComponent_subset Γ F x hy ⟨u,hu,hp⟩
  have hCoreAvoid (x : ℍ) (hx : x = z ∨ x = w) :
      Disjoint (ambientComponentImage Γ F x) N.support := by
    refine Set.disjoint_left.mpr ?_
    intro p hp hS
    rw [hN] at hS
    rcases hS with (hC | hD) | ⟨t,ht,rfl⟩
    · exact Set.disjoint_left.mp (hCutAvoid x c hcF) hp hC
    · exact Set.disjoint_left.mp (hCutAvoid x d hdF) hp hD
    · by_cases ht₀ : t = 0
      · subst t
        exact Set.disjoint_left.mp (hCutAvoid x c hcF) hp h₀
      by_cases ht₁ : t = ℓ
      · subst t
        exact Set.disjoint_left.mp (hCutAvoid x d hdF) hp h₁
      apply hAway t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀),lt_of_le_of_ne ht.2 ht₁⟩
      exact Or.inr (hx.elim (fun he => Or.inl (he ▸ hp)) (fun he => Or.inr (he ▸ hp)))
  obtain ⟨i,hi⟩ := moving_edge_old_waist_cycle_of_spine Γ F hs hd z hz c hcF δ hFrontC N D hCollars
    (hN.symm ▸ subset_union_left.trans subset_union_left) (hCoreAvoid z (Or.inl rfl))
  obtain ⟨j,hj⟩ := moving_edge_old_waist_cycle_of_spine Γ F hs hd w hw d hdF ε hFrontD N D hCollars
    (hN.symm ▸ subset_union_right.trans subset_union_left) (hCoreAvoid w (Or.inr rfl))
  have hNe : i ≠ j := by
    intro he
    subst j
    have hEq := (primitiveLoop_unorientedFreelyHomotopic_iff Γ _ _).mp
      (WP.Critical.ShortConfiguration.ClosedLoop.unoriented_trans hi
        (WP.Critical.ShortConfiguration.ClosedLoop.unoriented_symm hj))
    exact hcd ((Classes.class_representative Γ c).symm.trans (hEq.trans (Classes.class_representative Γ d)))
  refine ⟨N,D,i,j,hN,hDU,hNe,?_,hi,hj,hWidth,hCollars,hV,hE⟩
  have h₁ := Finset.card_erase_add_one (Finset.mem_univ i)
  have h₂ := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨Ne.symm hNe,Finset.mem_univ j⟩)
  rw [Finset.card_univ] at h₁
  omega

/-- Both designated old labels on a connecting arc thicken to distinct
actual frontier cycles in their original free classes. -/
theorem moving_edge_connecting_arc_old_waist_cycles_with_cells
    (F : Finset (Classes.Primitive Γ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (c d : Classes.Primitive Γ) (hcF : c ∈ F) (hdF : d ∈ F) (hcd : c ≠ d)
    (z w : ℍ) (hz : z ∈ cutOpen Γ F) (hw : w ∈ cutOpen Γ F)
    (δ ε : Γ)
    (hFrontC : axisLift Γ c δ ⊆ frontier (pieceDomain Γ F z))
    (hFrontD : axisLift Γ d ε ⊆ frontier (pieceDomain Γ F w))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection Γ (a 0) ∈ Classes.trace Γ c)
    (h₁ : OrbitSurface.projection Γ (a ℓ) ∈ Classes.trace Γ d)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉
      (Classes.trace Γ c ∪ Classes.trace Γ d) ∪
      (ambientComponentImage Γ F z ∪ ambientComponentImage Γ F w)) :
    ∃ (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (D : NeighborhoodData N)
      (i j : D.rotation.BoundaryCycle N),
      N.support = Classes.trace Γ c ∪ Classes.trace Γ d ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      i ≠ j ∧
      (((Finset.univ : Finset (D.rotation.BoundaryCycle N)).erase i).erase j).card ≤ 1 ∧
      (FreeLoops.primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic
          (NeighborhoodData.frontierLoop N D (cycleClosedLoop N D.rotation C i)) ∧
      (FreeLoops.primitiveLoop Γ (Classes.representative Γ d)).UnorientedFreelyHomotopic
          (NeighborhoodData.frontierLoop N D (cycleClosedLoop N D.rotation C j)) ∧
      (∑ q : D.rotation.BoundaryCycle N,
        ∑ t ∈ D.rotation.cycleDarts N q, (N.finish t.1 - N.start t.1)) =
        2*(Classes.length Γ c + Classes.length Γ d + ℓ) ∧
      NeighborhoodSpineCollars D ∧
      N.vertices.card = 2 ∧ Nat.card N.Edge = 3 := by
  obtain ⟨N,D,i,j,hN,_,hNe,hCount,hi,hj,hLen,hC,hV,hE⟩ :=
    moving_edge_connecting_arc_old_waist_cycles_with_cells_in Γ F hs hd c d hcF hdF hcd
      z w hz hw δ ε hFrontC hFrontD a ha ℓ hℓ hArc h₀ h₁ hAway univ isOpen_univ
      (Set.subset_univ _)
  exact ⟨N,D,i,j,hN,hNe,hCount,hi,hj,hLen,hC,hV,hE⟩

/-- Both original marked waist classes persist as distinct cycles. -/
theorem moving_edge_connecting_arc_old_waist_cycles
    (F : Finset (Classes.Primitive Γ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (c d : Classes.Primitive Γ) (hcF : c ∈ F) (hdF : d ∈ F) (hcd : c ≠ d)
    (z w : ℍ) (hz : z ∈ cutOpen Γ F) (hw : w ∈ cutOpen Γ F)
    (δ ε : Γ)
    (hFrontC : axisLift Γ c δ ⊆ frontier (pieceDomain Γ F z))
    (hFrontD : axisLift Γ d ε ⊆ frontier (pieceDomain Γ F w))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : InjOn (OrbitSurface.projection Γ ∘ a) (Icc 0 ℓ))
    (h₀ : OrbitSurface.projection Γ (a 0) ∈ Classes.trace Γ c)
    (h₁ : OrbitSurface.projection Γ (a ℓ) ∈ Classes.trace Γ d)
    (hAway : ∀ t ∈ Ioo 0 ℓ, OrbitSurface.projection Γ (a t) ∉
      (Classes.trace Γ c ∪ Classes.trace Γ d) ∪
      (ambientComponentImage Γ F z ∪ ambientComponentImage Γ F w)) :
    ∃ (N : EmbeddedNetwork.{0,0} (OrbitSurface Γ)) (D : NeighborhoodData N)
      (i j : D.rotation.BoundaryCycle N),
      N.support = Classes.trace Γ c ∪ Classes.trace Γ d ∪ (OrbitSurface.projection Γ ∘ a) '' Icc 0 ℓ ∧
      i ≠ j ∧
      (((Finset.univ : Finset (D.rotation.BoundaryCycle N)).erase i).erase j).card ≤ 1 ∧
      (FreeLoops.primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic
          (NeighborhoodData.frontierLoop N D (cycleClosedLoop N D.rotation C i)) ∧
      (FreeLoops.primitiveLoop Γ (Classes.representative Γ d)).UnorientedFreelyHomotopic
          (NeighborhoodData.frontierLoop N D (cycleClosedLoop N D.rotation C j)) ∧
      (∑ q : D.rotation.BoundaryCycle N,
        ∑ t ∈ D.rotation.cycleDarts N q, (N.finish t.1 - N.start t.1)) =
        2*(Classes.length Γ c + Classes.length Γ d + ℓ) := by
  obtain ⟨N,D,i,j,hN,hNe,hCount,hi,hj,hLen,_,_,_⟩ :=
    moving_edge_connecting_arc_old_waist_cycles_with_cells Γ F hs hd c d hcF hdF hcd z w hz hw δ ε
      hFrontC hFrontD a ha ℓ hℓ hArc h₀ h₁ hAway
  exact ⟨N,D,i,j,hN,hNe,hCount,hi,hj,hLen⟩

end WP.V5.Stage1.LeafNeighborhood
