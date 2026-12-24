import Papers.WP.Proof.Local.TwoRootExactMatching.Normalization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.JointMatchingExact
open WP.External WP.V5.Stage1.TwoRootContraction
variable {n r:ℕ}{D E:MulticurveCutData n r}(I:D.Isomorphism E)
 (c d:Fin D.components)(c' d':Fin E.components)(hcd:c≠d)(hcd':c'≠d')
 (h0:I.vertexEquiv c=c')(h1:I.vertexEquiv d=d')

/-- Delete the second ordered root from an actual whole vertex isomorphism. -/
def retainedIso : RetainedVertex d≃RetainedVertex d' where
  toFun v:=⟨I.vertexEquiv v.val,fun h=>v.property
    (I.vertexEquiv.injective (h.trans h1.symm))⟩
  invFun w:=⟨I.vertexEquiv.symm w.val,fun h=>w.property
    ((I.vertexEquiv.apply_symm_apply w.val).symm.trans ((congrArg I.vertexEquiv h).trans h1))⟩
  left_inv v:=Subtype.ext (I.vertexEquiv.symm_apply_apply v.val)
  right_inv w:=Subtype.ext (I.vertexEquiv.apply_symm_apply w.val)

include h0 in
theorem retained_collapse (v:Fin D.components):
    retainedIso I d d' h1 (collapse c d hcd v)=
      collapse c' d' hcd' (I.vertexEquiv v) := by
  by_cases hv:v=d
  · subst v
    apply Subtype.ext
    simp only [collapse_right,retainedIso,Equiv.coe_fn_mk,h0,h1]
  · have hv':I.vertexEquiv v≠d':=fun h=>hv (I.vertexEquiv.injective (h.trans h1.symm))
    apply Subtype.ext
    simp only [collapse,dite_eq_right hv,dite_eq_right hv',retainedIso,Equiv.coe_fn_mk]

def contractedVertexEquiv : Fin (D.components-1)≃Fin (E.components-1):=
  (retainedEnum d).symm.trans ((retainedIso I d d' h1).trans (retainedEnum d'))

include h0 in
theorem contracted_vertex_commutes (v:Fin D.components):
    contractedVertexEquiv I d d' h1 (contractVertex D c d hcd v)=
      contractVertex E c' d' hcd' (I.vertexEquiv v) := by
  change retainedEnum d' (retainedIso I d d' h1
    ((retainedEnum d).symm (retainedEnum d (collapse c d hcd v))))=_
  rw [Equiv.symm_apply_apply,retained_collapse I c d c' d' hcd hcd' h0 h1]
  rfl

include h0 in
theorem contracted_root_commutes:
    contractedVertexEquiv I d d' h1 (contractedRoot D c d hcd)=contractedRoot E c' d' hcd' := by
  have h:=contracted_vertex_commutes I c d c' d' hcd hcd' h0 h1 c
  simpa only [contractVertex_left,h0] using h

theorem contracted_retained_image (x:Fin (D.components-1)):
    (retainedEnum d').symm (contractedVertexEquiv I d d' h1 x)=
      retainedIso I d d' h1 ((retainedEnum d).symm x) := by
  exact (retainedEnum d').symm_apply_apply _

include h0 in
theorem contracted_genus_commutes (x:Fin (D.components-1)):
    (contractedCut E c' d' hcd').genus (contractedVertexEquiv I d d' h1 x)=
      (contractedCut D c d hcd).genus x := by
  change (if ((retainedEnum d').symm (contractedVertexEquiv I d d' h1 x)).val=c'
      then E.genus c'+E.genus d' else E.genus ((retainedEnum d').symm
        (contractedVertexEquiv I d d' h1 x)).val)=_
  rw [contracted_retained_image I d d' h1]
  let v:RetainedVertex d:=(retainedEnum d).symm x
  have hg0:E.genus c'=D.genus c:=by simpa only [h0] using I.genus_eq c
  have hg1:E.genus d'=D.genus d:=by simpa only [h1] using I.genus_eq d
  change (if I.vertexEquiv v.val=c' then E.genus c'+E.genus d'
    else E.genus (I.vertexEquiv v.val))=(if v.val=c then D.genus c+D.genus d else D.genus v.val)
  by_cases hv:v.val=c
  · simp only [hv,h0,ite_true,hg0,hg1]
  · have hv':I.vertexEquiv v.val≠c':=fun h=>hv (I.vertexEquiv.injective (h.trans h0.symm))
    simp only [hv,hv',ite_false,I.genus_eq]

/-- Genuine whole-cut contraction, with the SAME physical edge flips. It is
used only for finite reconstruction; actual surfaces are never identified. -/
def contractIsomorphism:
    (contractedCut D c d hcd).Isomorphism (contractedCut E c' d' hcd') where
  vertexEquiv:=contractedVertexEquiv I d d' h1
  flip:=I.flip
  genus_eq:=contracted_genus_commutes I c d c' d' hcd hcd' h0 h1
  cusp_eq i:=by
    change contractedVertexEquiv I d d' h1 (contractVertex D c d hcd (D.cuspVertex i))=_
    rw [contracted_vertex_commutes I c d c' d' hcd hcd' h0 h1,I.cusp_eq]
    rfl
  edge_eq e b:=by
    change contractedVertexEquiv I d d' h1 (contractVertex D c d hcd (D.edgeVertex (e,b)))=_
    rw [contracted_vertex_commutes I c d c' d' hcd hcd' h0 h1]
    exact congrArg (contractVertex E c' d' hcd') (I.edge_eq e b)

end WP.V5.Stage1.JointMatchingExact
