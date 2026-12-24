import Papers.WP.Proof.RandomGeometry.SphereOneEdgeCatalogue.GenusZero

/-! The original labelled-cusp stabilizer index is ONE on a stable
one-edge sphere cut. The separate global two-presentation factor is not
attributed to a nonexistent fixed-cut vertex automorphism. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Classical BigOperators
namespace WP.V5.Stage1.SphereEdge
open WP.External
variable {n:ℕ}(D:MulticurveCutData n 1)

/-- All actual cusp labels are fixed, and each cap contains a cusp, so
any original cut automorphism fixes EVERY component. -/
theorem sphere_flip_vertex_identity
    (hc:D.ConnectedWithin Finset.univ)
    (he:(∑c,D.genus c)+1+1=0+D.components)
    (hs:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (v:Equiv.Perm (Fin D.components))(hv:∀i,v (D.cuspVertex i)=D.cuspVertex i):
    v=Equiv.refl _:=by
  apply Equiv.ext
  intro c
  obtain ⟨i,rfl⟩:=sphere_cuspVertex_surjective D hc he hs c
  exact hv i

/-- No physical edge-side flip preserves the original labelled cut. -/
theorem sphere_flip_eq_false
    (hc:D.ConnectedWithin Finset.univ)
    (he:(∑c,D.genus c)+1+1=0+D.components)
    (hs:∀c,WP.Stable (D.genus c) (D.boundaryCount c))
    (b:Fin 1→Bool)(hb:D.FlipPreserves b):b=fun _=>false:=by
  obtain ⟨v,_hg,hv,hedge⟩:=hb
  have hvid:=sphere_flip_vertex_identity D hc he hs v hv
  subst v
  have hQ:=(sphere_one_edge_genera D hc he).1
  funext i
  have hi:i=0:=Subsingleton.elim _ _
  subst i
  cases h:b 0
  · rfl
  · have hh:=hedge 0 0
    have hbad:D.edgeVertex (0,0)=D.edgeVertex (0,1):=by
      simpa only [Equiv.refl_apply,h,ite_true,Fin.rev_zero,show (Fin.last 1:Fin 2)=1 from rfl] using hh
    exact (WP.RandomGeometry.OneEdgeCut.endpoints_ne D hc hQ hbad).elim

/-- Fixed-cut normalization with every original cusp label retained.
The global unordered-bipartition factor 1/2 is a different operation. -/
theorem sphere_one_edge_orientation_index
    (hc:D.ConnectedWithin Finset.univ)
    (he:(∑c,D.genus c)+1+1=0+D.components)
    (hs:∀c,WP.Stable (D.genus c) (D.boundaryCount c)):
    D.orientationStabilizerIndex=1:=by
  unfold MulticurveCutData.orientationStabilizerIndex
  have hf:D.FlipPreserves (fun _=>false):=by
    refine ⟨Equiv.refl _,?_,?_,?_⟩ <;> simp
  let _ : Unique {b:Fin 1→Bool//D.FlipPreserves b}:=
    ⟨⟨fun _=>false,hf⟩,fun b=>Subtype.ext (sphere_flip_eq_false D hc he hs b.val b.property)⟩
  exact Nat.card_unique

end WP.V5.Stage1.SphereEdge
