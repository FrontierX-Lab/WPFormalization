import Papers.WP.Proof.Local.OriginalPortUniform

/-! Compare independent recoding with sampling a true leaf, paying for the small-angle exception. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped unitInterval Topology ENNReal
namespace WP.V5.Brownian.BC.FiniteForestCoding
open Common CyclicReroot VertexRoot StarFactor SelectedChildJoint FiniteAnySidePriorProposal
open FiniteAnySideBaseProposal FiniteUniformRootMark RootPrefixGeometry NativeTVApplication
open WP.V5.Brownian.BC.Geometry OrdinaryOffspring.MarkedSpatialShape
open Common.Followup WPQStarClassCoupling WP.V5.Brownian.TangentCoding Metric

open private rank_count from Papers.WP.Proof.Local.RecordedRankTransfer

set_option maxHeartbeats 1600000 in
-- The leaf rank is an index in the selected child's shape inside a dependent forest seed.
theorem pair_port_comparison (K : Set ContourPair) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε)
    (A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ (d : FiniteForestSeed), d ∈ pairBudget k A K (ε / 2 / 12) →
      ForestCellSupport d →
      (∀ j : Fin (k + 2), noRightCubicAngles (forestRerootTree d j.val)) →
      ∀ X Y : Set ContourPair, (∀ x ∈ X, ∀ y, dist y x < ε → y ∈ Y) →
      retainedFraction (k + 1) A * volume {u : I | recodedPair k (u, d) ∈ X} ≤
        uniformForestCycle (k + 1) {j | (d,j) ∈ fullPair k ⁻¹' Y ∪ angleLoss k} := by
  obtain ⟨M,hM⟩ := uniform_local_turn K hK (ε/2) (half_pos hε)
  have hc := (tendsto_add_atTop_nat 1).eventually
    (both_costs_small A (ε/3) (by positivity))
  filter_upwards [hc,eventually_ge_atTop (2*M+2)] with k hk hlarge
  rintro d ⟨⟨⟨hd,⟨⟨C,t⟩,hA,hC⟩⟩,hT⟩,hg⟩ hs hr X Y hXY
  have he : jointCode (k + 2) d = Sum.inr (C,t) := hC.symm
  have hmem : jointCode (k + 2) d ∈ (Sum.inr : _ → JointCemetery) '' {(C,t)} :=
    ⟨(C,t),rfl,hC⟩
  obtain ⟨p,hBig,hPair⟩ := (jointCode_live_iff (k + 2) d hd {(C,t)}).mp hmem
  have hChild : d.2.2 p = t := congrArg Prod.snd (Set.mem_singleton_iff.mp hPair)
  subst t
  have hRead : storedPair k d = ownPair (d.2.2 p) := by
    rw [storedPair,he]
    rfl
  have hTree : treeRead k d = d.2.2 p := by
    rw [treeRead,he]
    rfl
  rw [mem_preimage,hRead] at hT
  rw [mem_preimage,hTree] at hg
  have hSize := (actual_recorded_child_size _ d hd C _ he).1
  change completeSideMass C ≤ A at hA
  apply rank_count (k+1) A (d.2.2 p).1.numLeaves (by omega) (by omega)
    (retainedRank d hd p) (retainedRank_injective d hd p)
  intro u hu j hj
  let i := (leafNodeOrder (d.2.2 p).1).symm j
  have hi : leafNodeOrder (d.2.2 p).1 i = j := Equiv.apply_symm_apply _ _
  change pairTurn (u,storedPair k d) ∈ X at hu
  rw [hRead] at hu
  by_cases ha : (d,retainedRank d hd p j) ∈ angleLoss k
  · exact Or.inr ha
  left
  have hh := same_port_error (k+1) A d hd p C he hBig i hs
    (hr (retainedRank d hd p j)) ha hA
  have hb := hM (d.2.2 p) (by omega) hT (strict_free _ _ _ (hs.2 p)) hg i u
    (by rw [hi]; exact hj)
  apply hXY _ hu
  exact contourPair_near ε _ (rankTree d p i) i (k+1) _
    (hh.1.trans_lt (hk.1.trans (by linarith))) (fun s => (hh.2 s).trans hk.2.le) hb.1 hb.2

end WP.V5.Brownian.BC.FiniteForestCoding
