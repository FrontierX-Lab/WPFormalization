import Papers.WP.Proof.Local.FullTwoCarrierMatching.JointPatterns

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.Stage1.TwoRootContraction
variable {n r:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)(hcd:c≠d)
 (hRoots:∀v:Fin D.components,v=c∨v=d)

/-- Two ordered actual vertices, with their ORIGINAL identities retained. -/
def orderedTwoVertexEquiv:Fin D.components≃Fin 2 where
  toFun v:=if v=c then 0 else 1
  invFun i:=if i=0 then c else d
  left_inv v:=by
    rcases hRoots v with h|h
    · subst v
      change (if (if c=c then (0:Fin 2) else 1)=0 then c else d)=c
      rw [ite_eq_left rfl,ite_eq_left rfl]
    · subst v
      change (if (if d=c then (0:Fin 2) else 1)=0 then c else d)=d
      rw [ite_eq_right hcd.symm,ite_eq_right (by decide:(1:Fin 2)≠0)]
  right_inv i:=by
    fin_cases i
    · change (if (if (0:Fin 2)=0 then c else d)=c then (0:Fin 2) else 1)=0
      rw [ite_eq_left rfl,ite_eq_left rfl]
    · change (if (if (1:Fin 2)=0 then c else d)=c then (0:Fin 2) else 1)=1
      rw [ite_eq_right (by decide:(1:Fin 2)≠0),ite_eq_right hcd.symm]

@[simp] theorem orderedTwoVertex_first:orderedTwoVertexEquiv D c d hcd hRoots c=0:=by
  change (if c=c then (0:Fin 2) else 1)=0
  exact ite_eq_left rfl

@[simp] theorem orderedTwoVertex_second:orderedTwoVertexEquiv D c d hcd hRoots d=1:=by
  change (if d=c then (0:Fin 2) else 1)=1
  exact ite_eq_right hcd.symm

/-- In the genuine no-exterior branch every original halfedge is a side
of the auxiliary root. No source count or geometric measure is changed. -/
def contractedAllSides:
    CarrierSide (contractedCut D c d hcd) (contractedRoot D c d hcd)≃(Fin r×Fin 2) where
  toFun:=Subtype.val
  invFun q:=⟨q,(contractVertex_eq_root_iff D c d hcd (D.edgeVertex q)).mpr (hRoots _)⟩
  left_inv _:=Subtype.ext rfl
  right_inv _:=rfl

/-- Every permutation of the TWO genuine germs is one literal edge flip. -/
theorem fin_two_equiv_is_flip (v:Fin 2≃Fin 2)(b:Fin 2):
    v b=if v 0==1 then b.rev else b := by
  have hne:(v 0).val≠(v 1).val:=by
    intro h
    exact (by decide:(0:Fin 2)≠1) (v.injective (Fin.ext h))
  have hv0:=(v 0).isLt
  have hv1:=(v 1).isLt
  have hrev:v 1=(v 0).rev:=by
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  fin_cases b
  · change v 0=if v 0==1 then (1:Fin 2) else 0
    generalize hh:v 0=a
    fin_cases a <;> decide
  · change v 1=if v 0==1 then (0:Fin 2) else 1
    rw [hrev]
    generalize hh:v 0=a
    fin_cases a <;> decide

end WP.V5.Stage1.FullJointMatching
