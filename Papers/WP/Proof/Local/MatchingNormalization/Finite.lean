import Papers.WP.Proof.Local.CutMatchingMultiplicity.Torsor

/-! Every actual whole-cut isomorphism type is finite by its literal
vertex/flip data, even when it is empty. No cardinality formula is assumed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace WP.V5.MatchingNormalization
open WP.External WP.V5.CutMatching
variable {n r:ℕ}(D E:MulticurveCutData n r)

instance finiteIsomorphism : Finite (D.Isomorphism E) :=
  Finite.of_injective (fun I:D.Isomorphism E=>(I.vertexEquiv,I.flip)) (by
    intro I J h
    exact isomorphism_ext I J (congrArg Prod.fst h) (congrArg Prod.snd h))

@[instance_reducible] def isomorphismFintype : Fintype (D.Isomorphism E) :=Fintype.ofFinite _

/-- Sum over EVERY actual root before passing to the full unrooted matching.
An arbitrary Fin root is not assumed Aut-invariant. -/
def rootedWholeEquiv (d:Fin E.components) :
    (Σc:Fin D.components,{I:D.Isomorphism E //I.vertexEquiv c=d})≃(D.Isomorphism E) where
  toFun a:=a.2.val
  invFun I:=⟨I.vertexEquiv.symm d,I,I.vertexEquiv.apply_symm_apply d⟩
  left_inv a:=by
    rcases a with ⟨c,I,hr⟩
    have hc:I.vertexEquiv.symm d=c:=by
      apply I.vertexEquiv.injective
      exact (I.vertexEquiv.apply_symm_apply d).trans hr.symm
    cases hc
    rfl
  right_inv I:=rfl

end WP.V5.MatchingNormalization
