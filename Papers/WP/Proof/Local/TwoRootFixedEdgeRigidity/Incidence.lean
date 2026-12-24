import Papers.WP.Proof.External.MulticurveCutIsomorphism
import Papers.WP.Proof.Local.TwoRootContraction.Exterior

/-! Fixed physical edge labels force any moved vertex to have just ONE
neighbour. Loop orientation choices are retained rather than suppressed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace WP.V5.Stage1.PairRigidity
open WP.External
variable {n r : ℕ} (D : MulticurveCutData n r) (I : D.Isomorphism D)

theorem other_endpoint_of_moved (a : Fin D.components) (ha : I.vertexEquiv a≠a)
    (q : Fin r×Fin 2) (hq : D.edgeVertex q=a) :
    D.edgeVertex (q.1,q.2.rev)=I.vertexEquiv a ∧
      I.vertexEquiv (I.vertexEquiv a)=a:=by
  have hflip : I.flip q.1=true:=by
    cases hf : I.flip q.1
    · have h:=I.edge_eq q.1 q.2
      simp only [hf,Bool.false_eq_true,ite_false,hq] at h
      exact False.elim (ha h)
    · rfl
  have h:=I.edge_eq q.1 q.2
  have k:=I.edge_eq q.1 q.2.rev
  simp only [hflip,ite_true,hq] at h
  simp only [hflip,ite_true,Fin.rev_rev,hq] at k
  exact ⟨h.symm,h.symm ▸ k⟩

theorem adjacent_vertex_of_moved (a b : Fin D.components) (ha : I.vertexEquiv a≠a)
    (hab : D.AdjacentWithin Finset.univ a b) : b=I.vertexEquiv a:=by
  obtain ⟨_ha,_hb,e,h|h⟩:=hab
  · have q:=(other_endpoint_of_moved D I a ha (e,0) h.1).1
    simpa only [show (0 : Fin 2).rev=1 from rfl,h.2] using q
  · have q:=(other_endpoint_of_moved D I a ha (e,1) h.1).1
    simpa only [show (1 : Fin 2).rev=0 from rfl,h.2] using q

end WP.V5.Stage1.PairRigidity
