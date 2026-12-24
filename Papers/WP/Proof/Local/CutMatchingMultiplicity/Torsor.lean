import Papers.WP.Proof.External.MulticurveCutIsomorphism

/-! Complete actual isomorphisms retain their physical side flips. These
are not replaced by a mere existence proof or by vertex labels alone. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace WP.V5.CutMatching
open WP.External
variable {n r:ℕ}{D E:MulticurveCutData n r}

theorem isomorphism_ext (a b:D.Isomorphism E)
    (hv:a.vertexEquiv=b.vertexEquiv)(hf:a.flip=b.flip) : a=b := by
  cases a
  cases b
  cases hv
  cases hf
  rfl

/-- A matching to the SAME descriptor is a torsor for its WHOLE group of
actual edge-labelled, cusp-labelled isomorphisms, including loop flips. -/
def matchingAutEquiv (I:E.Isomorphism D) : (E.Isomorphism D)≃(D.Isomorphism D) where
  toFun J:=I.symm.trans J
  invFun a:=I.trans a
  left_inv J:=by
    apply isomorphism_ext
    · apply Equiv.ext
      intro c
      simp only [MulticurveCutData.Isomorphism.trans,MulticurveCutData.Isomorphism.symm,
        Equiv.trans_apply,Equiv.symm_apply_apply]
    · funext e
      change (I.flip e ^^ (I.flip e ^^ J.flip e))=J.flip e
      cases I.flip e <;> cases J.flip e <;> rfl
  right_inv a:=by
    apply isomorphism_ext
    · apply Equiv.ext
      intro c
      simp only [MulticurveCutData.Isomorphism.trans,MulticurveCutData.Isomorphism.symm,
        Equiv.trans_apply,Equiv.apply_symm_apply]
    · funext e
      change (I.flip e ^^ (I.flip e ^^ a.flip e))=a.flip e
      cases I.flip e <;> cases a.flip e <;> rfl

end WP.V5.CutMatching
