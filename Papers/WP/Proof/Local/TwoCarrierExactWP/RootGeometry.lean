import Papers.WP.Proof.Local.TwoRootIndependentKernel.Coverage
import Papers.WP.Proof.Local.TwoRootCodeFibres.Normalization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.TwoCarrierExactWP
open WP.External WP.V5.Local WP.V5.Local.CutSlot
open WP.V5.Stage1.RootedMatchingIndex WP.V5.Stage1.JointMatching

/-- Coverage is transported by a WHOLE isomorphism with every physical
edge fixed and its possible flip retained. This is a two-root statement. -/
theorem rooted_edge_cover_back {n r:ℕ}(D E:MulticurveCutData n r)
    (rd:Fin 2→Fin D.components)(re:Fin 2→Fin E.components)
    (I:RootedMatching D E rd re)
    (hc:∀e:Fin r,∃b:Fin 2,∃i:Fin 2,E.edgeVertex (e,b)=re i):
    ∀e:Fin r,∃b:Fin 2,∃i:Fin 2,D.edgeVertex (e,b)=rd i := by
  intro e
  obtain ⟨b,i,hb⟩:=hc e
  let a:Fin 2:=if I.val.flip e then b.rev else b
  have hv:I.val.vertexEquiv (D.edgeVertex (e,a))=E.edgeVertex (e,b):=by
    have h:=I.val.edge_eq e a
    cases hf:I.val.flip e <;> simpa only [a,hf,Bool.false_eq_true,ite_false,ite_true,Fin.rev_rev] using h
  exact ⟨a,i,I.val.vertexEquiv.injective (hv.trans (hb.trans (I.property i).symm))⟩

/-- The two complete root degrees are forced by the genuine nominal labs;
no degree restriction or upper bound is an input. -/
theorem normal_root_degrees {n r k1 k2:ℕ}(D:MulticurveCutData n r)
    (c d:Fin D.components)(p:SlotPattern (k1+k2))(N:NormalMatching D c d p):
    Fintype.card (CarrierSide D c)=k1∧Fintype.card (CarrierSide D d)=k2 := by
  constructor
  · simpa only [Fintype.card_fin] using Fintype.card_congr (firstPhysicalLab D c d p N).symm
  · simpa only [Fintype.card_fin] using Fintype.card_congr (secondPhysicalLab D c d p N).symm

end WP.V5.Stage1.TwoCarrierExactWP
