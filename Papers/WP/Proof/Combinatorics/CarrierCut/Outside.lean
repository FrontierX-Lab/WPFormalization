import Papers.WP.Proof.Combinatorics.CarrierCut.Labellings
import Papers.WP.Proof.Statements.Basic

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.CarrierCut
open WP.External
open scoped BigOperators
variable {n r : ℕ} (D : MulticurveCutData n r)

/-- Every actual outside vertex has a positive boundary degree, proved from
original connectedness and a nonempty distinguished family. -/
lemma outside_slot_positive (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (hc : D.ConnectedWithin Finset.univ) (v : Fin D.components)
    (hv : v ∈ outsideVertices D U) : 0 < slotCount D v := by
  classical
  obtain ⟨root,hroot⟩ := hU
  have hvU : v ∉ U := (Finset.mem_sdiff.mp hv).2
  have hp := hc.2 root (Finset.mem_univ root) v (Finset.mem_univ v)
  have hex : ∃ q : Fin r × Fin 2, D.edgeVertex q=v := by
    cases hp with
    | refl => exact False.elim (hvU hroot)
    | tail hp ha =>
      obtain ⟨_,_,e,he|he⟩ := ha
      · exact ⟨(e,1),he.2⟩
      · exact ⟨(e,0),he.2⟩
  obtain ⟨q,hq⟩ := hex
  unfold slotCount
  exact Finset.card_pos.mpr ⟨q,by simp only [Finset.mem_filter,Finset.mem_univ,true_and];exact hq⟩

lemma outside_component_stable (U : Finset (Fin D.components))
    (hs : ∀ v, Stable (D.genus v) (D.boundaryCount v))
    (v : Fin D.components) (_hv : v ∈ outsideVertices D U) :
    Stable (D.genus v) (slotCount D v+cuspCount D v) := by
  simpa only [boundaryCount_eq D v,Nat.add_comm] using hs v

/-- The original large-genus source range PRODUCES a positive-genus outside
component for TWO roots as well as one. No exterior/witness result is data. -/
theorem outside_positive_genus (U : Finset (Fin D.components)) (hU : U.Nonempty) (g : ℕ)
    (hEuler : (∑ v, D.genus v)+r+1=g+D.components)
    (hCover : ∀ e : Fin r, D.edgeVertex (e,0) ∈ U ∨ D.edgeVertex (e,1) ∈ U)
    (hLarge : (∑ v ∈ U, D.genus v)+carrierSlots D U<g) :
    ∃ v ∈ outsideVertices D U, 0 < D.genus v := by
  classical
  by_contra hn
  have hz : ∀ v ∈ outsideVertices D U, D.genus v=0 := by
    intro v hv
    by_contra hne
    exact hn ⟨v,hv,Nat.pos_of_ne_zero hne⟩
  have hsum := sum_partition D U D.genus
  rw [Finset.sum_eq_zero hz,zero_add] at hsum
  obtain ⟨v,_⟩ := hU
  have hcomp : 1 ≤ D.components := by have h := v.isLt; omega
  have hedge := carrierSlots_eq_edges_add_internal D U hCover
  omega

theorem stable_outside_exists (U : Finset (Fin D.components)) (hU : U.Nonempty)
    (hc : D.ConnectedWithin Finset.univ) (g : ℕ)
    (hEuler : (∑ v, D.genus v)+r+1=g+D.components)
    (hCover : ∀ e : Fin r, D.edgeVertex (e,0) ∈ U ∨ D.edgeVertex (e,1) ∈ U)
    (hLarge : (∑ v ∈ U, D.genus v)+carrierSlots D U<g) :
    ∃ v ∈ outsideVertices D U, Stable (D.genus v) (slotCount D v) := by
  obtain ⟨v,hv,hg⟩ := outside_positive_genus D U hU g hEuler hCover hLarge
  have hk := outside_slot_positive D U hU hc v hv
  exact ⟨v,hv,by unfold Stable;omega⟩

end WP.V5.Stage1.CarrierCut
