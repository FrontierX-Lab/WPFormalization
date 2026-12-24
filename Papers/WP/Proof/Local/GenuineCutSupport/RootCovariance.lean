import Papers.WP.Proof.Local.GenuineCutSupport.Objects
import Papers.WP.Proof.Local.CarrierRootAutomorphisms.DoubleStar

/-! The legitimate-root predicate respects the full ordered-edge ambiguity,
including side flips. No genus threshold or root rigidity is assumed. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical BigOperators
namespace WP.V5.CutSupport
open WP.External
variable {n r : ℕ} {D E : MulticurveCutData n r}

theorem all_edges_incident_transport (a : D.Isomorphism E) (c : Fin D.components)
    (h : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c) :
    ∀ e : Fin r, ∃ b : Fin 2, E.edgeVertex (e,b)=a.vertexEquiv c := by
  intro e
  obtain ⟨b,hb⟩:=h e
  exact ⟨if a.flip e then b.rev else b,
    (a.edge_eq e b).symm.trans (congrArg a.vertexEquiv hb)⟩

theorem legitimateRoot_transport (a : D.Isomorphism E) (M : ℕ)
    (c : Fin D.components) :
    legitimateRoot D M c ↔ legitimateRoot E M (a.vertexEquiv c) := by
  constructor
  · rintro ⟨hstar,hcap⟩
    refine ⟨all_edges_incident_transport a c hstar,?_⟩
    simpa only [a.genus_eq c,←a.boundaryCount_eq c] using hcap
  · rintro ⟨hstar,hcap⟩
    have hs:=all_edges_incident_transport a.symm (a.vertexEquiv c) hstar
    refine ⟨?_,?_⟩
    · simpa only [MulticurveCutData.Isomorphism.symm,Equiv.symm_apply_apply] using hs
    · simpa only [a.genus_eq c,←a.boundaryCount_eq c] using hcap

/-- Every ordered edge contributes a distinct physical boundary slot to a
star root, even when some edges are loops. No halfside is discarded. -/
theorem edge_count_le_boundaryCount (c:Fin D.components)
    (hstar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c) :
    r≤D.boundaryCount c := by
  choose side hside using hstar
  let f:Fin r→D.Boundary c:=fun e=>Sum.inr ⟨(e,side e),hside e⟩
  have hi:Function.Injective f:=by
    intro e d hed
    have he:((⟨(e,side e),hside e⟩:{p:Fin r×Fin 2//D.edgeVertex p=c}))=
        ⟨(d,side d),hside d⟩:=Sum.inr.inj hed
    exact congrArg (fun x:{p:Fin r×Fin 2//D.edgeVertex p=c}=>x.val.1) he
  change r≤Fintype.card (D.Boundary c)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hi

/-- Two genuinely distinct eligible roots bound the entire ambient genus.
This proof uses BOTH actual root complexity bounds, not the incorrect h+k
root-exchange criterion. -/
theorem two_legitimate_roots_genus_le (M g:ℕ) (c d:Fin D.components)
    (hcd:c≠d) (hc:legitimateRoot D M c) (hd:legitimateRoot D M d)
    (hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑v,D.genus v)+r+1=g+D.components) : g≤M+1 := by
  let k:=Fintype.card (WP.V5.Local.CutSlot.CarrierSide D c)
  let lab:Fin k≃WP.V5.Local.CutSlot.CarrierSide D c:=(Fintype.equivFin _).symm
  have hv:=CarrierRootAut.double_star_vertices D c d lab hcd hc.1 hd.1 hConnected
  have hcount:D.components=2:=by
    have hh:=congrArg Finset.card hv
    simpa only [Finset.card_univ,Fintype.card_fin,Finset.card_pair hcd] using hh
  have hsum:(∑v,D.genus v)=D.genus c+D.genus d:=by
    rw [hv,Finset.sum_pair hcd]
  have hrc:=edge_count_le_boundaryCount c hc.1
  have hrd:=edge_count_le_boundaryCount d hd.1
  have hcc:=hc.2
  have hdc:=hd.2
  omega

/-- In the source's sufficiently-large-genus regime the invariant sum of
legitimate roots contains at most one term. No root-invariance field. -/
theorem legitimateRoot_unique (M g:ℕ) (hLarge:M+2<g)
    (hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑v,D.genus v)+r+1=g+D.components)
    (c d:Fin D.components) (hc:legitimateRoot D M c) (hd:legitimateRoot D M d) : c=d := by
  by_contra hcd
  have hh:=two_legitimate_roots_genus_le M g c d hcd hc hd hConnected hEuler
  omega

/-- The invariant finite root sum is the actual selected root term AFTER
its uniqueness has been proved from the source complexity budget. -/
theorem sum_legitimateRoot_eq {V:Type*} [AddCommMonoid V]
    (M g:ℕ) (hLarge:M+2<g) (hConnected:D.ConnectedWithin Finset.univ)
    (hEuler:(∑v,D.genus v)+r+1=g+D.components) (c:Fin D.components)
    (hc:legitimateRoot D M c) (f:Fin D.components→V) :
    (∑v:Fin D.components,if legitimateRoot D M v then f v else 0)=f c := by
  classical
  rw [Finset.sum_eq_single c]
  · exact ite_eq_left hc
  · intro v _hv hvc
    have hn:¬legitimateRoot D M v:=by
      intro hv
      exact hvc (legitimateRoot_unique M g hLarge hConnected hEuler v c hv hc)
    exact ite_eq_right hn
  · intro hn
    exact False.elim (hn (Finset.mem_univ c))

end WP.V5.CutSupport
