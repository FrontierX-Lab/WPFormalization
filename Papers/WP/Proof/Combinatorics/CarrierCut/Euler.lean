import Papers.WP.Proof.Combinatorics.CarrierCut.Edges

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace WP.V5.Stage1.CarrierCut
open WP.External
open scoped BigOperators
variable {n r : ℕ} (D : MulticurveCutData n r)

/-- Literal signed outside genus for any number of selected carriers.
The c=2 correction is +1. Original Euler and incidence derive it. -/
theorem outside_genus (U : Finset (Fin D.components)) (g : ℕ)
    (hEuler : (∑ v, D.genus v)+r+1=g+D.components)
    (hCover : ∀ e : Fin r, D.edgeVertex (e,0) ∈ U ∨ D.edgeVertex (e,1) ∈ U) :
    (∑ v ∈ outsideVertices D U, (D.genus v : ℤ))=
      (g : ℤ)-(∑ v ∈ U, (D.genus v : ℤ))-(carrierSlots D U : ℤ)+
        ((D.internalEdges U).card : ℤ)+((outsideVertices D U).card : ℤ)+(U.card : ℤ)-1 := by
  have hp := sum_partition D U (fun v => (D.genus v : ℤ))
  have hk := carrierSlots_eq_edges_add_internal D U hCover
  have hc := outside_count D U
  have he : (∑ v, (D.genus v : ℤ))+(r : ℤ)+1=(g : ℤ)+(D.components : ℤ) := by exact_mod_cast hEuler
  omega

/-- The natural deficit is a proved nonnegative loss for the source connected
actual graph. No extra outside-genus bound or allocation condition is assumed. -/
theorem outside_genus_add_deficit (U : Finset (Fin D.components)) (g : ℕ)
    (hc : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ v, D.genus v)+r+1=g+D.components)
    (hCover : ∀ e : Fin r, D.edgeVertex (e,0) ∈ U ∨ D.edgeVertex (e,1) ∈ U) :
    (∑ v ∈ outsideVertices D U, D.genus v)+
      ((∑ v ∈ U, D.genus v)+carrierSlots D U+1-
        ((D.internalEdges U).card+(outsideVertices D U).card+U.card))=g := by
  have hp := sum_partition D U D.genus
  have hk := carrierSlots_eq_edges_add_internal D U hCover
  have hv := outside_count D U
  have hconn := connected_components_le D hc
  omega

/-- Exact literal TWO distinguished-root source formula. Their order and
separate label groups have not been quotiented or identified. -/
theorem two_roots_outside_genus (c1 c2 : Fin D.components) (hne : c1 ≠ c2) (g : ℕ)
    (hEuler : (∑ v, D.genus v)+r+1=g+D.components)
    (hCover : ∀ e : Fin r,
      D.edgeVertex (e,0) ∈ ({c1,c2} : Finset (Fin D.components)) ∨
        D.edgeVertex (e,1) ∈ ({c1,c2} : Finset (Fin D.components))) :
    (∑ v ∈ outsideVertices D {c1,c2}, (D.genus v : ℤ))=
      (g : ℤ)-(D.genus c1 : ℤ)-(D.genus c2 : ℤ)-(carrierSlots D {c1,c2} : ℤ)+
        ((D.internalEdges {c1,c2}).card : ℤ)+((outsideVertices D {c1,c2}).card : ℤ)+1 := by
  classical
  have h := outside_genus D {c1,c2} g hEuler hCover
  simp only [Finset.sum_pair hne,Finset.card_pair hne] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith

end WP.V5.Stage1.CarrierCut
