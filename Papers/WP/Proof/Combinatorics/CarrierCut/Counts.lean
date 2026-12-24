import Papers.WP.Proof.Combinatorics.CarrierCut.Connectivity
import Papers.WP.Proof.RandomGeometry.CutBoundaryProduct

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace WP.V5.Stage1.CarrierCut
open WP.External
open scoped BigOperators
variable {n r : ℕ} (D : MulticurveCutData n r)

def cuspCount (v : Fin D.components) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => D.cuspVertex j=v)).card

def slotCount (v : Fin D.components) : ℕ :=
  (Finset.univ.filter (fun q : Fin r × Fin 2 => D.edgeVertex q=v)).card

def carrierSlots (U : Finset (Fin D.components)) : ℕ :=
  (Finset.univ.filter (fun q : Fin r × Fin 2 => D.edgeVertex q ∈ U)).card

def outsideVertices (U : Finset (Fin D.components)) : Finset (Fin D.components) := Finset.univ \ U

lemma boundaryCount_eq (v : Fin D.components) : D.boundaryCount v=cuspCount D v+slotCount D v := by
  simp only [MulticurveCutData.boundaryCount,MulticurveCutData.Boundary,Fintype.card_sum,
    cuspCount,slotCount,Fintype.card_subtype]

lemma carrierSlots_eq_sum (U : Finset (Fin D.components)) :
    carrierSlots D U=∑ v ∈ U, slotCount D v := by
  classical
  exact (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin r × Fin 2)) U D.edgeVertex).symm

lemma selected_cusps_eq_sum (U : Finset (Fin D.components)) :
    (D.cuspSet U).card=∑ v ∈ U, cuspCount D v := by
  classical
  exact (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n)) U D.cuspVertex).symm

lemma sum_slots : (∑ v, slotCount D v)=2*r := by
  classical
  simpa only [slotCount,Finset.mem_univ,Finset.filter_true,Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using
    Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin r × Fin 2))
      (Finset.univ : Finset (Fin D.components)) D.edgeVertex

lemma sum_cusps : (∑ v, cuspCount D v)=n := by
  classical
  simpa only [cuspCount,Finset.mem_univ,Finset.filter_true,Finset.card_univ,Fintype.card_fin] using
    Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n))
      (Finset.univ : Finset (Fin D.components)) D.cuspVertex

lemma outside_count (U : Finset (Fin D.components)) :
    (outsideVertices D U).card+U.card=D.components := by
  classical
  simpa only [outsideVertices,Finset.card_univ,Fintype.card_fin] using
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)

lemma sum_partition {M : Type*} [AddCommMonoid M] (U : Finset (Fin D.components))
    (f : Fin D.components → M) :
    (∑ v ∈ outsideVertices D U, f v)+(∑ v ∈ U, f v)=∑ v, f v := by
  classical
  exact Finset.sum_sdiff (Finset.subset_univ U)

lemma outside_cusps (U : Finset (Fin D.components)) :
    (∑ v ∈ outsideVertices D U, cuspCount D v)=n-(D.cuspSet U).card := by
  have h := sum_partition D U (cuspCount D)
  rw [sum_cusps D,←selected_cusps_eq_sum D U] at h
  omega

end WP.V5.Stage1.CarrierCut
