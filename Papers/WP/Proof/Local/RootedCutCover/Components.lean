import Papers.WP.Proof.Local.EligibleRootProfile.Exterior
import Papers.WP.Proof.Critical.CutGraphData

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Stage1.RootedCutCover
open WP.External WP.V5.Local.CutSlot WP.V5.Stage1.CarrierCount
open WP.V5.Stage1.EligibleProfile

/-- Every vertex of an actual connected star is the root or the opposite
endpoint of a physical root slot. This bounds component count independently
of ambient genus and original cusp labels. -/
theorem star_components_le_slots_add_one {n r k : ℕ}
    (D : MulticurveCutData n r) (c : Fin D.components) (lab : Fin k≃CarrierSide D c)
    (hStar : ∀e : Fin r,∃b : Fin 2,D.edgeVertex (e,b)=c)
    (hConnected : D.ConnectedWithin Finset.univ) : D.components≤k+1 := by
  classical
  let f : Option (Fin k)→Fin D.components := fun i =>
    match i with
    | none => c
    | some i => oppositeVertex D c lab i
  have hf : Function.Surjective f := by
    intro v
    by_cases hv : v=c
    · exact ⟨none,hv.symm⟩
    · obtain ⟨i,hi⟩ := outside_slot_exists D c lab hStar hConnected v hv
      exact ⟨some i,hi⟩
  have hh := Fintype.card_le_of_surjective f hf
  simpa only [Fintype.card_fin,Fintype.card_option] using hh

/-- Actual complete boundary count = original cusp labels at the root +
all physical root slots. In particular neither summand is a new model. -/
theorem boundary_count_cusp_add_slots {n r k : ℕ}
    (D : MulticurveCutData n r) (c : Fin D.components) (lab : Fin k≃CarrierSide D c) :
    D.boundaryCount c=cuspCount D c+k := by
  have hl : k=Fintype.card (CarrierSide D c) := by
    simpa only [Fintype.card_fin] using Fintype.card_congr lab
  calc
    _ = Fintype.card ({i : Fin n // D.cuspVertex i=c} ⊕ CarrierSide D c) :=
      Fintype.card_congr (Equiv.refl _)
    _ = Fintype.card {i : Fin n // D.cuspVertex i=c}+Fintype.card (CarrierSide D c) :=
      Fintype.card_sum
    _ = _ := by rw [←cuspCount_eq,←hl]

/-- ALL actual eligible cut classes lie in one genus/cusp-independent
finite range of cut orders, component counts and root genus/cusp/slot data.
This is the needed finite source catalogue budget, not a bound field. -/
theorem eligible_cut_finite_budget {n r k : ℕ} (D : MulticurveCutData n r)
    (M : ℕ) (c : Fin D.components) (lab : Fin k≃CarrierSide D c)
    (hc : c∈eligibleRoots D M) (hConnected : D.ConnectedWithin Finset.univ) :
    r≤M+2 ∧ D.components≤M+3 ∧ D.genus c≤M+2 ∧ cuspCount D c≤M+2 ∧ k≤M+2 := by
  have hb := (mem_eligibleRoots D M c).mp hc
  have hs := physical_slot_count_le_boundaryCount D c lab
  have he := incident_edge_count_le D c lab hb.2
  have hv := star_components_le_slots_add_one D c lab hb.2 hConnected
  have hp := boundary_count_cusp_add_slots D c lab
  omega

end WP.V5.Stage1.RootedCutCover
