import Papers.WP.Proof.External.MulticurveCutIsomorphism
import Papers.WP.Proof.Local.SlotPatternQuotient.Fibres

/-! Genuine complete cut-isomorphism covariance of ALL physical slots.
Ordered edges and individual cusps remain fixed; loop germs may reverse. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set
open scoped Classical BigOperators
namespace WP.V5.CutLabCovariance
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SlotQuotient
variable {n r k:ℕ}{D E:MulticurveCutData n r}(I:D.Isomorphism E)(c:Fin D.components)

def sideEquiv : CarrierSide D c≃CarrierSide E (I.vertexEquiv c) :=
  I.halfEdgeEquiv.subtypeEquiv (by
    intro q
    rw [I.halfEdgeEquiv_incidence]
    exact I.vertexEquiv.injective.eq_iff.symm)

def moveLab (lab:Fin k≃CarrierSide D c) : Fin k≃CarrierSide E (I.vertexEquiv c) :=
  lab.trans (sideEquiv I c)

@[simp] theorem moveLab_edge (lab:Fin k≃CarrierSide D c)(i:Fin k) :
    edgeOf E (I.vertexEquiv c) (moveLab I c lab) i=edgeOf D c lab i := rfl

theorem moveLab_opposite (lab:Fin k≃CarrierSide D c)(i:Fin k) :
    oppositeVertex E (I.vertexEquiv c) (moveLab I c lab) i=
      I.vertexEquiv (oppositeVertex D c lab i) := by
  change E.edgeVertex ((lab i).val.1,
    (if I.flip (lab i).val.1 then (lab i).val.2.rev else (lab i).val.2).rev)=
      I.vertexEquiv (D.edgeVertex ((lab i).val.1,(lab i).val.2.rev))
  have h:=(I.edge_eq (lab i).val.1 (lab i).val.2.rev).symm
  cases hb:I.flip (lab i).val.1 <;> simpa only [hb,Bool.false_eq_true,ite_false,ite_true,Fin.rev_rev] using h

theorem selfEdges_transport : selfEdges E (I.vertexEquiv c)=selfEdges D c := by
  ext e
  rw [mem_selfEdges,mem_selfEdges]
  constructor
  · intro h b
    apply I.vertexEquiv.injective
    rw [I.edge_eq]
    exact h _
  · intro h b
    cases hb:I.flip e with
    | false=>
      simpa only [hb,Bool.false_eq_true,ite_false] using
        (I.edge_eq e b).symm.trans (congrArg I.vertexEquiv (h b))
    | true=>
      simpa only [hb,ite_true,Fin.rev_rev] using
        (I.edge_eq e b.rev).symm.trans (congrArg I.vertexEquiv (h b.rev))

theorem pairFiber_transport (lab:Fin k≃CarrierSide D c)(e:Fin r) :
    pairFiber E (I.vertexEquiv c) (moveLab I c lab) e=pairFiber D c lab e := by
  ext i
  simp only [mem_pairFiber,moveLab_edge]

theorem outerFiber_transport (lab:Fin k≃CarrierSide D c)(v:Fin D.components) :
    outerFiber E (I.vertexEquiv c) (moveLab I c lab) (I.vertexEquiv v)=outerFiber D c lab v := by
  ext i
  simp only [mem_outerFiber,moveLab_opposite,I.vertexEquiv.injective.eq_iff]

theorem outsideVertices_transport (lab:Fin k≃CarrierSide D c) :
    outsideVertices E (I.vertexEquiv c) (moveLab I c lab)=
      (outsideVertices D c lab).map I.vertexEquiv.toEmbedding := by
  ext v
  obtain ⟨w,rfl⟩:=I.vertexEquiv.surjective v
  simp only [Finset.mem_map_equiv,Equiv.symm_apply_apply,mem_outsideVertices,
    outerFiber_transport,I.vertexEquiv.injective.ne_iff]

theorem movedExterior (he:HasExterior D c)(lab:Fin k≃CarrierSide D c) :
    HasExterior E (I.vertexEquiv c) := by
  obtain ⟨i,hi⟩:=lab_exterior D c he lab
  refine ⟨moveLab I c lab i,?_⟩
  change oppositeVertex E (I.vertexEquiv c) (moveLab I c lab) i≠I.vertexEquiv c
  rw [moveLab_opposite]
  exact I.vertexEquiv.injective.ne hi

end WP.V5.CutLabCovariance
