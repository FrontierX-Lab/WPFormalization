import Papers.WP.Proof.Combinatorics.LeadingCandidates.Candidates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
namespace WP.V5.Stage1.LeadingCandidates
open WP.External WP.Critical WP.V5.Stage1.ProfileCover WP.V5.Stage1.ProfileNonleading
open WP.V5.Stage1.CarrierCut WP.V5.Stage1.CutClassified
variable {r q : ℕ}

lemma candidate_root_stable (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h : Fin q → ℕ)
    (root : Fin q) (hr : root∈leadingCandidates S U h) :
    root∈stableOutside S U (parentGenus root 1) := by
  have hnot := candidate_outside S U h root hr
  have ho : root∈outsideVertices S.emptyCuspData U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hnot⟩
  have hd := outside_slot_positive S.emptyCuspData U hU hS root ho
  unfold stableOutside baseCut CutClassified.stableVertices CutSkeleton.cutData
  apply Finset.mem_filter.mpr
  refine ⟨ho,?_⟩
  have hs : Stable 1 (slotCount S.emptyCuspData root) := by unfold Stable;omega
  simpa only [parentGenus,ite_true,slotCount,CutSkeleton.emptyCuspData,CutSkeleton.cutData] using hs

lemma candidate_stable_set (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h : Fin q → ℕ)
    (root : Fin q) (hr : root∈leadingCandidates S U h) :
    stableOutside S U (parentGenus root 1)={root} := by
  have hcard := (Finset.mem_filter.mp hr).2.2.2.2.1
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hcard
  have hm := candidate_root_stable S hS U hU h root hr
  rw [hv] at hm
  have he := Finset.mem_singleton.mp hm
  simpa only [he] using hv

/-- Every fixed candidate root has EXACTLY c original slots, derived from
the original source slot sum and leading conditions, not a root-degree field. -/
theorem candidate_root_degree (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h : Fin q → ℕ)
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (root : Fin q) (hr : root∈leadingCandidates S U h) : S.degree root=U.card := by
  let D := baseCut S (parentGenus root 1)
  let v : Fin D.components := root
  have hset : stableVertices D U={v} := candidate_stable_set S hS U hU h root hr
  have hsum : (∑ i, stableDegrees D U i)=slotCount D v := by
    change (∑ i, WP.V5.Stage1.CarrierFamily.dataOn D (stableVertices D U) (slotCount D) i)=_
    rw [WP.V5.Stage1.CarrierFamily.sum_dataOn,hset,Finset.sum_singleton]
  have hs := source_slots D U hU hS hCover
  obtain ⟨_,hTwo,_,hSigma,hk⟩ := (Finset.mem_filter.mp hr).2.2
  change (∑ i, stableDegrees D U i)+(oneCaps S U (parentGenus root 1)).card+
    2*(twoCaps S U (parentGenus root 1)).card+2*(S.emptyCuspData.internalEdges U).card=
      carrierSlots S.emptyCuspData U at hs
  have he : slotCount D v=U.card := by rw [hsum] at hs;omega
  exact (degree_eq_base_slots S (parentGenus root 1) root).trans he

/-- Every OTHER original exterior component at a fixed leading candidate
has degree one. No cap-degree assumption is added to the factorization. -/
theorem candidate_other_degree_one (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h : Fin q → ℕ)
    (root : Fin q) (hr : root∈leadingCandidates S U h) (v : Fin q) (hv : v∉U) (hne : v≠root) :
    S.degree v=1 := by
  let D := baseCut S (parentGenus root 1)
  have hset : stableVertices D U={root} := candidate_stable_set S hS U hU h root hr
  have hTwo := (Finset.mem_filter.mp hr).2.2.2.1
  have hempty : degreeTwoCaps D U=∅ := Finset.card_eq_zero.mp hTwo
  have hvOut : v∈outsideVertices D U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩
  have hclass : v∈(degreeOneCaps D U ∪ degreeTwoCaps D U) ∪ stableVertices D U := by
    rw [outside_partition D U hU hS]
    exact hvOut
  rcases Finset.mem_union.mp hclass with hc|hs
  · rcases Finset.mem_union.mp hc with h1|h2
    · exact (degree_eq_base_slots S (parentGenus root 1) v).trans (Finset.mem_filter.mp h1).2.2
    · rw [hempty] at h2;exact (Finset.notMem_empty _ h2).elim
  · rw [hset] at hs;exact (hne (Finset.mem_singleton.mp hs)).elim

end WP.V5.Stage1.LeadingCandidates
