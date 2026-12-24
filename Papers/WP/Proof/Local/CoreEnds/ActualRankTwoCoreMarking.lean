import Papers.WP.Proof.Local.CoreEnds.ActualMarkedCatalog
import Papers.WP.Proof.Local.RankTwo.ActualIntegralCoreMarking
import Papers.WP.Proof.Topology.ActualMarkedCoreOrientedDeck

/-! Native integral end marking of the actual two-generator convex core. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set FundamentalGroup
open scoped UpperHalfPlane MatrixGroups Topology
open LeanEval.Topology.ClassificationOfSurfaces

namespace WP.V5.Local.CoreEnds

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.RankTwo
open WP.V5.Stage1 WP.Topology WP.Topology.CanonicalOrientableBoundary
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels

/-- Transfer the standard cuff marking through the literal compact core
and its original based covering, keeping the actual signed end deck data. -/
private theorem transfer_canonical_core_marking
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (PrimitiveAxisBridge.Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (PrimitiveAxisBridge.Classes.representative Δ c).axis)
      (Ico 0 (PrimitiveAxisBridge.Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint
      (PrimitiveAxisBridge.Classes.trace Δ c) (PrimitiveAxisBridge.Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (hD : pieceGroup Δ F z = l.group) (hC : pieceDomain Δ F z = CoreCover.coreDomain (Deck Γ))
    (e₀ : H1Marking (Deck Γ)) {g b : ℕ} (valid : 1 ≤ g ∨ 1 ≤ b)
    (U : StandardOrientable.PairModel (finiteCutCompactCore Δ F z hz)
      (markedCoreBoundary Δ F hs hd z hz hf) g b)
    (x : Quot (OrientableRel g b)) (w : Fin b → ℤ × ℤ)
    (hMark : ∀ _ : H1Marking (FundamentalGroup (Quot (OrientableRel g b)) x),
      ∀ p : ∀ j : Fin b, Path x (freeArc g b j 0),
      ∃ e₂ : H1Marking (FundamentalGroup (Quot (OrientableRel g b)) x),
        ∀ j, (e₂ (Abelianization.of (routedLoopClass (p j)
          (canonicalBoundaryLoop g b valid j)))).toAdd = w j) :
    ∃ (M : CoreEndCatalog Γ b) (e : H1Marking (Deck Γ)),
      ∀ j, (e (Abelianization.of (M.ends j).generator)).toAdd = w j := by
  obtain ⟨L,q,p,ε,he⟩ := actual_marked_core_oriented_deck Δ F hs hd z hz hf U valid x
  let m := coherentLiftOnEqualSubgroup l (pieceGroup Δ F z) hD
  let φ := q.trans m.equivalence
  let e₁ := φ.abelianizationCongr.trans e₀
  obtain ⟨e₂,h₂⟩ := hMark e₁ p
  let e := φ.symm.abelianizationCongr.trans e₂
  let hε (j : Fin b) := (he j).1
  let M := actualOrientedMarkedCatalog Δ F hs hd z hz Γ l hD hC L ε hε
  have hDeck (j : Fin b) : φ (routedLoopClass (p j) (canonicalBoundaryLoop g b valid j)) =
      (M.ends j).generator := by
    change m.equivalence (q _) = _
    rw [(he j).2,actualOrientedMarkedCatalog_generator]
  refine ⟨M,e,fun j => ?_⟩
  change (e₂ (φ.symm.abelianizationCongr (Abelianization.of (M.ends j).generator))).toAdd = _
  rw [abelianizationCongr_of,←hDeck,φ.symm_apply_apply]
  exact h₂ j

set_option maxHeartbeats 1600000 in
-- The transport specializes the same doubled core through several dependent pair models.
/-- The actual two-generator convex core has its original oriented
physical end catalogue and integral Abelianization marking. -/
theorem actual_two_generator_core_marking (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (a b : Deck Γ) (hgen : Subgroup.closure ({a,b} : Set (Deck Γ)) = ⊤) (hn : ¬Commute a b) :
    Nonempty (PantsCoreMarking Γ) ∨ Nonempty (TorusCoreMarking Γ) := by
  let : IsCancelSMul (Deck Γ) ℍ := CoherentLift.native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free (Deck Γ) l
  have hfg : (Deck Γ).FG := (Group.fg_iff_subgroup_fg _).mp
    (Group.fg_iff.mpr ⟨{a,b},hgen,(Set.finite_singleton b).insert a⟩)
  have hnc : ¬IsCyclic (Deck Γ) := fun h => by
    let : IsCyclic (Deck Γ) := h
    exact hn (mul_comm' a b)
  let C := CoreCover.coreDomain (Deck Γ)
  let hi := FGCore.core_invariant (Deck Γ) l
  let hc := CoreCover.coreDomain_closed (Deck Γ)
  let hConv := CoreCover.coreDomain_convex (Deck Γ)
  let hG := StrongFGCore.Classical.finitelyGenerated_core_geometry (Deck Γ) l hfg hnc
  let o := hG.1.choose
  let ho := hG.1.choose_spec
  let hB := CompactCoreBoundary.core_boundary_compact (Deck Γ) l hfg hnc
  let Δ := wallEvenSL l.group C o ho
  let : DiscreteTopology Δ := wallEvenSL_discrete l.group C hi hc hConv hG.2.1 o ho
  let : IsCancelSMul Δ ℍ := wallEvenSL_free l.group C hi hc hConv hG.2.1 o ho
  let F := CoreDoubleSeam.seamClasses l.group C hi hc hConv hG.2.1 o ho hB
  let hO := CoreDoubleSeam.interior_subset_cutOpen l.group C hi hc hConv hG.2.1 o ho hB ho
  let hD := CoreCatalogue.even_finite_area l.group C hi hc hConv hG.2.1 o ho hG.2.2.1
  let hs := CoreDoubleSeam.seamClasses_simple l.group C hi hc hConv hG.2.1 o ho hB
  let hd := CoreDoubleSeam.seamClasses_disjoint l.group C hi hc hConv hG.2.1 o ho hB
  let K := finiteCutCompactCore Δ F o hO
  let B := OriginalBD.borderedGeometry Δ F o hO hD hs hd
  have hGroup := CoreDoubleSeam.pieceGroup_eq l.group C hi hc hConv hG.2.1 o ho hB
  have hDomain := CoreDoubleSeam.pieceDomain_eq l.group C hi hc hConv hG.2.1 o ho hB
  obtain ⟨e₀,_,_⟩ := actual_two_generator_integral_h1_marking Γ l a b hgen hn
  obtain ⟨_,_,_,_,hType⟩ := two_generated_actual_core_topological_type Γ l a b hgen hn
  have hCases : (B.genus = 0 ∧ B.cusps + B.boundaries = 3) ∨
      (B.genus = 1 ∧ B.cusps + B.boundaries = 1) := hType
  obtain ⟨Bfree,m,U,hFree,_,hm,_⟩ := OriginalBD.borderedGeometry_genus_semantics Δ F o hO hD hs hd
  have hM : m = B.cusps + B.boundaries := hm.trans (Nat.add_comm _ _)
  let marking (g b : ℕ) :=
    transfer_canonical_core_marking Δ F hs hd o hO hD Γ l hGroup hDomain e₀ (g := g) (b := b)
  let M := markedCoreBoundary Δ F hs hd o hO hD
  have hU : Nonempty (StandardOrientable.PairModel K M B.genus (B.cusps + B.boundaries)) := by
    change Nonempty (StandardOrientable.PairModel K
      (markedCoreBoundary Δ F hs hd o hO hD) B.genus (B.cusps + B.boundaries))
    rw [← hFree, ← hM]
    exact ⟨U⟩
  rcases hCases with ⟨hg,hN⟩ | ⟨hg,hN⟩
  · have hU₀ : Nonempty (StandardOrientable.PairModel K M 0 3) := by
      simpa only [hg,hN] using hU
    obtain ⟨V⟩ := hU₀
    obtain ⟨E,e,he⟩ := marking 0 3 (Or.inr (by decide)) V canonicalPantsBase pantsBoundaryH1
      canonical_pants_integral_boundary
    exact Or.inl ⟨⟨E,e,he⟩⟩
  · have hU₁ : Nonempty (StandardOrientable.PairModel K M 1 1) := by
      simpa only [hg,hN] using hU
    obtain ⟨V⟩ := hU₁
    have hTorus (e₁ : H1Marking (FundamentalGroup (Quot (OrientableRel 1 1)) canonicalTorusBase))
        (p : ∀ j : Fin 1, Path canonicalTorusBase (freeArc 1 1 j 0)) :
        ∃ e₂ : H1Marking (FundamentalGroup (Quot (OrientableRel 1 1)) canonicalTorusBase),
          ∀ j, (e₂ (Abelianization.of (routedLoopClass (p j)
            (canonicalBoundaryLoop 1 1 (Or.inl (by decide)) j)))).toAdd = 0 := by
      obtain ⟨e₂,h₂⟩ := canonical_torus_integral_boundary e₁ (p 0)
      exact ⟨e₂,fun j => (Subsingleton.elim 0 j) ▸ h₂⟩
    obtain ⟨E,e,he⟩ := marking 1 1 (Or.inl (by decide)) V canonicalTorusBase (fun _ => 0) hTorus
    exact Or.inr ⟨⟨E,e,he⟩⟩

end WP.V5.Local.CoreEnds
