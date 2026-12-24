import Papers.WP.Proof.Combinatorics.CarrierFamily.Enumeration

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.CarrierFamily
open WP.External WP.V5.Stage1.CarrierCut
open scoped BigOperators
variable {n r : ℕ} (D : MulticurveCutData n r)

lemma component_stable (U : Finset (Fin D.components))
    (hs : ∀ v, Stable (D.genus v) (D.boundaryCount v)) :
    ∀ i, Stable (genera D U i) (cusps D U i+slots D U i) := by
  intro i
  have h := hs (enumeration D U i).val
  simpa only [CarrierCut.boundaryCount_eq D _,genera,cusps,slots,dataOn] using h

lemma outside_component_stable (U : Finset (Fin D.components))
    (hs : ∀ v, Stable (D.genus v) (D.boundaryCount v)) :
    ∀ i, Stable (genera D (outsideVertices D U) i)
      (slots D (outsideVertices D U) i+cusps D (outsideVertices D U) i) := by
  intro i
  simpa only [Nat.add_comm] using component_stable D (outsideVertices D U) hs i

lemma source_carrier_slots (U : Finset (Fin D.components)) :
    (∑ i, ((slots D U i) : ℤ))=(carrierSlots D U : ℤ) := by
  have h := sum_dataOn D U (slotCount D)
  change (∑ i, slots D U i)=_ at h
  rw [←carrierSlots_eq_sum D U] at h
  exact_mod_cast h

lemma source_outside_slots (U : Finset (Fin D.components))
    (hCover : ∀ e : Fin r, D.edgeVertex (e,0) ∈ U ∨ D.edgeVertex (e,1) ∈ U) :
    (∑ i, ((slots D (outsideVertices D U) i) : ℤ))=
      (carrierSlots D U : ℤ)-2*((D.internalEdges U).card : ℤ) := by
  have hsum := sum_partition D U (slotCount D)
  rw [sum_slots D,←carrierSlots_eq_sum D U] at hsum
  have hk := carrierSlots_eq_edges_add_internal D U hCover
  have hf := sum_dataOn D (outsideVertices D U) (fun v => (slotCount D v : ℤ))
  change (∑ i, ((slots D (outsideVertices D U) i) : ℤ))=_ at hf
  have hsZ : (∑ v ∈ outsideVertices D U, (slotCount D v : ℤ))+
      (carrierSlots D U : ℤ)=2*(r : ℤ) := by exact_mod_cast hsum
  rw [hf]
  omega

lemma source_cusps (U : Finset (Fin D.components)) :
    (∑ i, ((cusps D (outsideVertices D U) i) : ℤ))+
      (∑ i, ((cusps D U i) : ℤ))=(n : ℤ) := by
  have ho := sum_dataOn D (outsideVertices D U) (fun v => (cuspCount D v : ℤ))
  have hi := sum_dataOn D U (fun v => (cuspCount D v : ℤ))
  change (∑ i, ((cusps D (outsideVertices D U) i) : ℤ))=_ at ho
  change (∑ i, ((cusps D U i) : ℤ))=_ at hi
  rw [ho,hi,sum_partition]
  exact_mod_cast sum_cusps D

lemma source_euler (U : Finset (Fin D.components)) (g : ℕ)
    (hEuler : (∑ v, D.genus v)+r+1=g+D.components)
    (hCover : ∀ e : Fin r, D.edgeVertex (e,0) ∈ U ∨ D.edgeVertex (e,1) ∈ U) :
    (∑ i, ((genera D (outsideVertices D U) i) : ℤ))+(∑ i, ((genera D U i) : ℤ))+
      (carrierSlots D U : ℤ)-((D.internalEdges U).card : ℤ)+1=
        (g : ℤ)+((outsideVertices D U).card : ℤ)+(U.card : ℤ) := by
  have ho := sum_dataOn D (outsideVertices D U) (fun v => (D.genus v : ℤ))
  have hi := sum_dataOn D U (fun v => (D.genus v : ℤ))
  change (∑ i, ((genera D (outsideVertices D U) i) : ℤ))=_ at ho
  change (∑ i, ((genera D U i) : ℤ))=_ at hi
  rw [ho,hi]
  have he := CarrierCut.outside_genus D U g hEuler hCover
  omega

end WP.V5.Stage1.CarrierFamily
