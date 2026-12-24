import Papers.WP.Proof.Local.CarrierCounting.Roots
import Papers.WP.Proof.Local.CutSlot.Counts

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Stage1.EligibleProfile
open WP.External WP.V5.Local.CutSlot WP.V5.Stage1.CarrierCount
open scoped BigOperators

/-- Physical carrier slots inject into the SAME actual complete root
boundary catalogue. Cusps are not confused with physical edge slots. -/
theorem physical_slot_count_le_boundaryCount {n r k : ℕ}
    (D : MulticurveCutData n r) (c : Fin D.components) (lab : Fin k≃CarrierSide D c) :
    k≤D.boundaryCount c := by
  let f : Fin k→D.Boundary c := fun i => Sum.inr (lab i)
  have hi : Function.Injective f := by
    intro i j he
    exact lab.injective (Sum.inr.inj he)
  change k≤Fintype.card (D.Boundary c)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hi

/-- The actual ALL-root complexity budget PRODUCES the printed large-genus
root-plus-physical-slots condition; no nonzero fibre premise is needed. -/
theorem eligible_root_source_large {n r k : ℕ} (D : MulticurveCutData n r)
    (M g : ℕ) (c : Fin D.components) (lab : Fin k≃CarrierSide D c)
    (hc : c∈eligibleRoots D M) (hg : M+2<g) :
    D.genus c+k<g ∧ D.genus c≤M+2 ∧ k≤M+2 := by
  have hp := physical_slot_count_le_boundaryCount D c lab
  have hb := (mem_eligibleRoots D M c).mp hc
  omega

/-- Every eligible actual star root in the large-genus count has a TRUE
exterior physical side, supplying the original SlotPattern constructor.
Connectedness/Euler are the original normal cut hypotheses. -/
theorem eligible_root_has_exterior {n r k : ℕ} (D : MulticurveCutData n r)
    (M g : ℕ) (c : Fin D.components) (lab : Fin k≃CarrierSide D c)
    (hc : c∈eligibleRoots D M) (hg : M+2<g)
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑v,D.genus v)+r+1=g+D.components) :
    ∃i : Fin k,oppositeVertex D c lab i≠c := by
  exact exterior_of_large_genus D c lab ((mem_eligibleRoots D M c).mp hc).2 hConnected g hEuler
    (eligible_root_source_large D M g c lab hc hg).1

/-- Empty cuts cannot contribute to the actual bounded-root count at large
genus. This is derived; the zero cut is NOT deleted from earlier identities. -/
theorem eligible_root_cut_order_pos {n r k : ℕ} (D : MulticurveCutData n r)
    (M g : ℕ) (c : Fin D.components) (lab : Fin k≃CarrierSide D c)
    (hc : c∈eligibleRoots D M) (hg : M+2<g)
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑v,D.genus v)+r+1=g+D.components) : 0<r := by
  obtain ⟨i,_hi⟩ := eligible_root_has_exterior D M g c lab hc hg hConnected hEuler
  exact lt_of_le_of_lt (Nat.zero_le (lab i).val.1.val) (lab i).val.1.isLt

/-- The complementary genus witness is ACTUAL and positive, so later
classification need not assume a high-genus exterior model or w>=1. -/
theorem eligible_root_outside_positive_genus {n r k : ℕ} (D : MulticurveCutData n r)
    (M g : ℕ) (c : Fin D.components) (lab : Fin k≃CarrierSide D c)
    (hc : c∈eligibleRoots D M) (hg : M+2<g)
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑v,D.genus v)+r+1=g+D.components) :
    ∃v∈outsideVertices D c lab,0<D.genus v := by
  exact outside_positive_genus D c lab ((mem_eligibleRoots D M c).mp hc).2 hConnected g hEuler
    (eligible_root_source_large D M g c lab hc hg).1

end WP.V5.Stage1.EligibleProfile
