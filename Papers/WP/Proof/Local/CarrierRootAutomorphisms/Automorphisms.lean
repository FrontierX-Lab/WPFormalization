import Papers.WP.Proof.Local.CarrierRootAutomorphisms.DoubleStar

/-! Root and vertex rigidity for the full edge-labelled ambiguity. Only
the genuine large-genus threshold 2*h+k<g is used; h+k<g is insufficient. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set
open scoped Classical BigOperators
namespace WP.V5.CarrierRootAut
open WP.External WP.V5.Local.CutSlot
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)
  (hStar:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=c)
  (hconn:D.ConnectedWithin Finset.univ) (g:ℕ)
  (hEuler:(∑v:Fin D.components,D.genus v)+r+1=g+D.components)
  (hLarge:2*D.genus c+k<g)

include lab hStar hconn g hEuler hLarge

theorem automorphism_root_fixed (a:D.Isomorphism D) : a.vertexEquiv c=c := by
  by_contra hne
  have hd:∀e:Fin r,∃b:Fin 2,D.edgeVertex (e,b)=a.vertexEquiv c := by
    intro e
    obtain ⟨b,hb⟩:=hStar e
    exact ⟨if a.flip e then b.rev else b,(a.edge_eq e b).symm.trans (congrArg a.vertexEquiv hb)⟩
  have hg:=double_star_complexity D c (a.vertexEquiv c) lab (Ne.symm hne)
    hStar hd hconn (a.genus_eq c) g hEuler
  omega

/-- Root fixation does NOT delete loop reversals. It does fix every vertex
of an edge-labelled star, by testing its actual incident edge. -/
theorem automorphism_vertices_fixed (a:D.Isomorphism D) : ∀v,a.vertexEquiv v=v := by
  have hroot:=automorphism_root_fixed D c lab hStar hconn g hEuler hLarge a
  intro v
  by_cases hv:v=c
  · simpa only [hv] using hroot
  · obtain ⟨i,hi⟩:=outside_slot_exists D c lab hStar hconn v hv
    let e:Fin r:=(lab i).val.1
    let b:Fin 2:=(lab i).val.2
    have hb:D.edgeVertex (e,b)=c:=(lab i).property
    have hbr:D.edgeVertex (e,b.rev)=v:=hi
    have hflip:a.flip e=false:=by
      cases hf:a.flip e with
      | false=>rfl
      | true=>
        have h:=a.edge_eq e b
        rw [hb,hroot,hf] at h
        simp only [ite_true] at h
        exact False.elim (hv (hbr.symm.trans h.symm))
    have h:=a.edge_eq e b.rev
    simpa only [hbr,hflip,Bool.false_eq_true,ite_false] using h

/-- The root-preserving and unrooted flip predicates coincide HERE, after
the own root-rigidity proof. This is not an ordinary input. -/
theorem flipPreserves_root_witness (b:Fin r→Bool) :
    D.FlipPreserves b ↔ ∃a:D.Isomorphism D,a.flip=b ∧ a.vertexEquiv c=c := by
  constructor
  · rintro ⟨v,hg,hc,he⟩
    let a:D.Isomorphism D:=⟨v,b,hg,hc,he⟩
    exact ⟨a,rfl,automorphism_root_fixed D c lab hStar hconn g hEuler hLarge a⟩
  · rintro ⟨a,rfl,_⟩
    exact ⟨a.vertexEquiv,a.genus_eq,a.cusp_eq,a.edge_eq⟩
end WP.V5.CarrierRootAut
