import Papers.WP.Proof.Local.CutSlot.Exterior
import Papers.WP.Proof.External.MulticurveCutIsomorphism

/-! Two distinct centres of an actual connected star force exactly two
vertices. This finite graph argument retains loops/zero-edge degeneracies
rather than imposing a separate source classification assumption. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set
open scoped Classical BigOperators
namespace WP.V5.CarrierRootAut
open WP.External WP.V5.Local.CutSlot
variable {n r k : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)

include lab

theorem opposite_eq_second_center
    (hcd:c≠d) (hd:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=d) (i:Fin k) :
    oppositeVertex D c lab i=d := by
  obtain ⟨b,hb⟩:=hd (lab i).val.1
  have hi: D.edgeVertex ((lab i).val.1,(lab i).val.2)=c:=(lab i).property
  have hi0 := hi
  change D.edgeVertex ((lab i).val.1,((lab i).val.2).rev)=d
  generalize hs:(lab i).val.2=s at hi0 ⊢
  fin_cases s <;> fin_cases b
  · exact False.elim (hcd (hi0.symm.trans hb))
  · change D.edgeVertex ((lab i).val.1,1)=d
    exact hb
  · change D.edgeVertex ((lab i).val.1,0)=d
    exact hb
  · exact False.elim (hcd (hi0.symm.trans hb))

theorem double_star_vertices
    (hcd:c≠d) (hc:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)
    (hd:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=d)
    (hconn:D.ConnectedWithin Finset.univ) :
    (Finset.univ:Finset (Fin D.components))={c,d} := by
  ext v
  simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
  by_cases hv:v=c
  · exact Or.inl hv
  · obtain ⟨i,hi⟩:=outside_slot_exists D c lab hc hconn v hv
    exact Or.inr (hi.symm.trans (opposite_eq_second_center D c d lab hcd hd i))

theorem double_star_complexity
    (hcd:c≠d) (hc:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)
    (hd:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=d)
    (hconn:D.ConnectedWithin Finset.univ) (hgen:D.genus d=D.genus c)
    (g:ℕ) (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components) :
    g≤2*D.genus c+k := by
  have hv:=double_star_vertices D c d lab hcd hc hd hconn
  have hcount:D.components=2 := by
    have h:=congrArg Finset.card hv
    simpa only [Finset.card_univ,Fintype.card_fin,Finset.card_pair hcd] using h
  have hsum:(∑v:Fin D.components,D.genus v)=D.genus c+D.genus d :=by
    rw [hv,Finset.sum_pair hcd]
  have hr:=incident_edge_count_le D c lab hc
  omega
end WP.V5.CarrierRootAut
