import Papers.WP.Proof.Local.CutSlot.Exterior
import Papers.WP.Proof.Local.SlotProof.EdgeCount

noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace WP.V5.Local.CutSlot
open WP.External
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)

def cuspCount (v : Fin D.components) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => D.cuspVertex j=v)).card

lemma cuspCount_eq (v : Fin D.components) :
    cuspCount D v=Fintype.card {j : Fin n // D.cuspVertex j=v} := by
  simp only [cuspCount,Fintype.card_subtype]

lemma sum_cuspCount : (∑ v : Fin D.components, cuspCount D v)=n := by
  simpa only [cuspCount,Finset.mem_univ,Finset.filter_true,Finset.card_univ,Fintype.card_fin] using
    Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin n))
      (Finset.univ : Finset (Fin D.components)) D.cuspVertex

variable (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c)
  (hConnected : D.ConnectedWithin Finset.univ)

include hStar hConnected

lemma outside_count_add_one : (outsideVertices D c lab).card+1=D.components := by
  rw [outsideVertices_eq D c lab hStar hConnected]
  simpa only [Finset.card_univ,Fintype.card_fin] using
    Finset.card_erase_add_one (s := (Finset.univ : Finset (Fin D.components))) (Finset.mem_univ c)

lemma sum_outside_add {A : Type*} [AddCommMonoid A] (f : Fin D.components → A) :
    (∑ v ∈ outsideVertices D c lab, f v)+f c=∑ v : Fin D.components, f v := by
  rw [outsideVertices_eq D c lab hStar hConnected]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ c)

omit hStar hConnected in
lemma sum_blocks_eq {A : Type*} [AddCommMonoid A] (f : Fin D.components → A) :
    (∑ b : {s // s ∈ blocks D c lab}, f ((outsideBlockEquiv D c lab).symm b).val)=
      ∑ v ∈ outsideVertices D c lab, f v := by
  calc
    _ = ∑ v : {v // v ∈ outsideVertices D c lab}, f v.val :=
      Equiv.sum_comp (outsideBlockEquiv D c lab).symm (fun v => f v.val)
    _ = _ := by simp only [Finset.sum_coe_sort]

/-- The source large-genus proviso yields an ACTUAL positive-genus outside
vertex, not merely a formal nonempty partition. -/
lemma outside_positive_genus (g : ℕ)
    (hEuler : (∑ v : Fin D.components, D.genus v)+r+1=g+D.components)
    (hLarge : D.genus c+k < g) :
    ∃ v ∈ outsideVertices D c lab, 0 < D.genus v := by
  by_contra hn
  have hz : ∀ v ∈ outsideVertices D c lab, D.genus v=0 := by
    intro v hv
    by_contra he
    exact hn ⟨v,hv,Nat.pos_of_ne_zero he⟩
  have hzero : (∑ v ∈ outsideVertices D c lab, D.genus v)=0 := Finset.sum_eq_zero hz
  have hsum := sum_outside_add D c lab hStar hConnected D.genus
  rw [hzero] at hsum
  have hr := incident_edge_count_le D c lab hStar
  have hc := c.isLt
  omega

variable (hExterior : ∃ i : Fin k, oppositeVertex D c lab i ≠ c)

omit hConnected in
lemma edge_count_add_pairs : r+(toSlotPattern D c lab hExterior).selfPairs=k := by
  have hcard := Fintype.card_congr (edgeEquiv D c lab hExterior hStar)
  simp only [Fintype.card_fin] at hcard
  have hedge := SlotProof.edge_count_proof (toSlotPattern D c lab hExterior)
  have hpairs := SlotProof.paired_slot_card (toSlotPattern D c lab hExterior)
  have hle := Finset.card_le_card
    (Finset.subset_univ ((toSlotPattern D c lab hExterior).pairs.biUnion id))
  rw [hpairs] at hle
  simp only [Finset.card_univ,Fintype.card_fin] at hle
  omega

/-- The signed genus allocation follows from the ORIGINAL connected-cut Euler
identity. No desired allocation is supplied as a hypothesis. -/
lemma outside_genus (g : ℕ)
    (hEuler : (∑ v : Fin D.components, D.genus v)+r+1=g+D.components) :
    (∑ b : {s // s ∈ blocks D c lab}, (D.genus ((outsideBlockEquiv D c lab).symm b).val : ℤ))=
      (g : ℤ)-D.genus c-k+(toSlotPattern D c lab hExterior).selfPairs+
        (toSlotPattern D c lab hExterior).exteriorCount := by
  rw [sum_blocks_eq D c lab (fun v => (D.genus v : ℤ))]
  have hsum := sum_outside_add D c lab hStar hConnected (fun v => (D.genus v : ℤ))
  have hcount := outside_count_add_one D c lab hStar hConnected
  have hedge := edge_count_add_pairs D c lab hStar hExterior
  have hext := exteriorCount_eq D c lab hExterior
  have hEulerZ : (∑ v : Fin D.components, (D.genus v : ℤ))+(r : ℤ)+1=
      (g : ℤ)+D.components := by exact_mod_cast hEuler
  omega

end WP.V5.Local.CutSlot
