import Papers.WP.Proof.Local.FullTwoCarrierMatching.PairedSlots
import Papers.WP.Proof.Critical.CutSkeletonDegree
import Papers.WP.Proof.Local.CutSlot.Definitions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox
variable {n r k1 k2:ℕ}(p:FullSlotPattern (k1+k2))(hEmpty:p.blocks=∅)
 (e:Fin r≃Fin (Fintype.card (EmptyPair p)))

/-- ONE physical pair gives ONE edge and its two original oriented germs. -/
def emptyGermSlotEquiv:(Fin r×Fin 2)≃Fin (k1+k2):=
  (Equiv.prodCongr (e.trans (Fintype.equivFin (EmptyPair p)).symm) (Equiv.refl (Fin 2))).trans
    (emptySlotEquiv p hEmpty)

def emptySkeleton:CutSkeleton r 2 where
  edgeVertex q:=if (emptyGermSlotEquiv p hEmpty e q).val<k1 then 0 else 1

def emptyNominalCut (h0 h1:ℕ)(cusps:Fin n→Fin 2):MulticurveCutData n r:=
  (emptySkeleton p hEmpty e).cutData (fun v=>if v=0 then h0 else h1) cusps

variable (h0 h1:ℕ)(cusps:Fin n→Fin 2)
local notation "D"=>emptyNominalCut p hEmpty e h0 h1 cusps
local notation "L"=>emptyGermSlotEquiv p hEmpty e

/-- Exact first-root side labels in the genuine b=0 decoder. -/
def emptyFirstLab:Fin k1≃CarrierSide D (0:Fin 2):=Equiv.ofBijective
  (fun i=>⟨(L).symm (Fin.castAdd k2 i),by
    change (if (L ((L).symm (Fin.castAdd k2 i))).val<k1 then (0:Fin 2) else 1)=0
    rw [Equiv.apply_symm_apply]
    exact ite_eq_left i.isLt⟩)
  (by
    constructor
    · intro i j hij
      have h:=congrArg L (congrArg Subtype.val hij)
      simp only [Equiv.apply_symm_apply] at h
      apply Fin.ext
      exact congrArg (fun z:Fin (k1+k2)=>z.val) h
    · intro q
      have hq:(L q.val).val<k1:=by
        by_contra hh
        have h:=q.property
        change (if (L q.val).val<k1 then (0:Fin 2) else 1)=0 at h
        simp only [ite_eq_right hh] at h
        exact (by decide:(1:Fin 2)≠0) h
      let i:Fin k1:=⟨(L q.val).val,hq⟩
      refine ⟨i,?_⟩
      apply Subtype.ext
      have hi:Fin.castAdd k2 i=L q.val:=Fin.ext rfl
      change (L).symm (Fin.castAdd k2 i)=q.val
      rw [hi,Equiv.symm_apply_apply])

/-- Exact second-root side labels; the roots are ordered and not quotiented. -/
def emptySecondLab:Fin k2≃CarrierSide D (1:Fin 2):=Equiv.ofBijective
  (fun i=>⟨(L).symm (Fin.natAdd k1 i),by
    change (if (L ((L).symm (Fin.natAdd k1 i))).val<k1 then (0:Fin 2) else 1)=1
    rw [Equiv.apply_symm_apply]
    apply ite_eq_right
    simp only [Fin.val_natAdd]
    omega⟩)
  (by
    constructor
    · intro i j hij
      have h:=congrArg L (congrArg Subtype.val hij)
      simp only [Equiv.apply_symm_apply] at h
      apply Fin.ext
      have hv:=congrArg Fin.val h
      simpa only [Fin.val_natAdd,Nat.add_left_cancel_iff] using hv
    · intro q
      have hq:¬(L q.val).val<k1:=by
        intro hh
        have h:=q.property
        change (if (L q.val).val<k1 then (0:Fin 2) else 1)=1 at h
        simp only [ite_eq_left hh] at h
        exact (by decide:(0:Fin 2)≠1) h
      let j:=L q.val
      let i:Fin k2:=⟨j.val-k1,by have hj:=j.isLt;omega⟩
      refine ⟨i,?_⟩
      apply Subtype.ext
      have hi:Fin.natAdd k1 i=L q.val:=by
        apply Fin.ext
        change k1+(j.val-k1)=j.val
        omega
      change (L).symm (Fin.natAdd k1 i)=q.val
      rw [hi,Equiv.symm_apply_apply])

@[simp] theorem emptyFirstLab_germ (i:Fin k1):
    (emptyFirstLab p hEmpty e h0 h1 cusps i).val=(L).symm (Fin.castAdd k2 i):=rfl

@[simp] theorem emptySecondLab_germ (i:Fin k2):
    (emptySecondLab p hEmpty e h0 h1 cusps i).val=(L).symm (Fin.natAdd k1 i):=rfl

end WP.V5.Stage1.FullJointMatching
