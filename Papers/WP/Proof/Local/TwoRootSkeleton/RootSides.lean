import Papers.WP.Proof.Local.TwoRootSkeleton.Incidence

/-! Each root has precisely its own complete slot block. Both side germs
of a shared physical seam are retained without duplicating the edge. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.TwoRootSkeleton
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.Stage1.TwoRootNominal WP.V5.Stage1.TwoRootSplit
variable {n r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
  (gen : Fin (Fintype.card (Vertex p))→ℕ)
  (cusps : Fin n→Fin (Fintype.card (Vertex p)))
  (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)))
  (h0 h1 : ℕ) (col : Fin n→Fin 2)
local notation "D"=>nominalTwoCut p gen cusps e h0 h1 col
local notation "L"=>nominalLab p gen cusps e

theorem nominal_first_edge_iff (q : Fin r×Fin 2) :
    (D).edgeVertex q=Fin.castSucc (root p) ↔
      ∃hq : (nominalCut p gen cusps e).edgeVertex q=root p,((L).symm ⟨q,hq⟩).val<k1:=by
  unfold nominalTwoCut
  rw [split_edge_first_iff (nominalCut p gen cusps e) (root p) h0 h1
    (nominalSideColour p gen cusps e) (fun i=>col i.val) q]
  constructor
  · rintro ⟨hq,hcol⟩
    exact ⟨hq,by simpa [nominalSideColour] using hcol⟩
  · rintro ⟨hq,hi⟩
    exact ⟨hq,by simp [nominalSideColour,hi]⟩

theorem nominal_second_edge_iff (q : Fin r×Fin 2) :
    (D).edgeVertex q=Fin.last (Fintype.card (Vertex p)) ↔
      ∃hq : (nominalCut p gen cusps e).edgeVertex q=root p,¬((L).symm ⟨q,hq⟩).val<k1:=by
  unfold nominalTwoCut
  change (splitRoot (nominalCut p gen cusps e) (root p) h0 h1
    (nominalSideColour p gen cusps e) (fun i=>col i.val)).edgeVertex q=
      Fin.last (nominalCut p gen cusps e).components ↔ _
  rw [split_edge_second_iff (nominalCut p gen cusps e) (root p) h0 h1
    (nominalSideColour p gen cusps e) (fun i=>col i.val) q]
  constructor
  · rintro ⟨hq,hcol⟩
    exact ⟨hq,by simpa [nominalSideColour] using hcol⟩
  · rintro ⟨hq,hi⟩
    exact ⟨hq,by simp [nominalSideColour,hi]⟩

/-- The complete first root side fibre, not only an upper bound. -/
def firstRootLab : Fin k1≃CarrierSide D (Fin.castSucc (root p)):=
  Equiv.ofBijective
    (fun i=>⟨(L (Fin.castAdd k2 i)).val,
      (nominal_first_edge_iff p gen cusps e h0 h1 col _).mpr
        ⟨(L (Fin.castAdd k2 i)).property,by
          change ((L).symm (L (Fin.castAdd k2 i))).val<k1
          simpa only [Equiv.symm_apply_apply,Fin.val_castAdd] using i.isLt⟩⟩)
    (by
      constructor
      · intro i j hij
        have hval : (L (Fin.castAdd k2 i)).val=(L (Fin.castAdd k2 j)).val:=
          congrArg (fun a : CarrierSide D (Fin.castSucc (root p))=>a.val) hij
        have h : L (Fin.castAdd k2 i)=L (Fin.castAdd k2 j):=Subtype.ext hval
        have hindex:=congrArg Fin.val ((L).injective h)
        exact Fin.ext hindex
      · intro q
        obtain ⟨hq,hi⟩:=(nominal_first_edge_iff p gen cusps e h0 h1 col q.val).mp q.property
        let a : CarrierSide (nominalCut p gen cusps e) (root p):=⟨q.val,hq⟩
        let i : Fin k1:=⟨((L).symm a).val,hi⟩
        refine ⟨i,?_⟩
        apply Subtype.ext
        have he : Fin.castAdd k2 i=(L).symm a:=Fin.ext rfl
        change (L (Fin.castAdd k2 i)).val=q.val
        rw [he,Equiv.apply_symm_apply])

/-- The complete second root side fibre with its OWN factorial action. -/
def secondRootLab : Fin k2≃CarrierSide D (Fin.last (Fintype.card (Vertex p))):=
  Equiv.ofBijective
    (fun i=>⟨(L (Fin.natAdd k1 i)).val,
      (nominal_second_edge_iff p gen cusps e h0 h1 col _).mpr
        ⟨(L (Fin.natAdd k1 i)).property,by
          change ¬((L).symm (L (Fin.natAdd k1 i))).val<k1
          simp only [Equiv.symm_apply_apply,Fin.val_natAdd];omega⟩⟩)
    (by
      constructor
      · intro i j hij
        have hval : (L (Fin.natAdd k1 i)).val=(L (Fin.natAdd k1 j)).val:=
          congrArg (fun a : CarrierSide D (Fin.last (Fintype.card (Vertex p)))=>a.val) hij
        have h : L (Fin.natAdd k1 i)=L (Fin.natAdd k1 j):=Subtype.ext hval
        have hindex:=congrArg Fin.val ((L).injective h)
        apply Fin.ext
        simpa only [Fin.val_natAdd,Nat.add_left_cancel_iff] using hindex
      · intro q
        obtain ⟨hq,hi⟩:=(nominal_second_edge_iff p gen cusps e h0 h1 col q.val).mp q.property
        let a : CarrierSide (nominalCut p gen cusps e) (root p):=⟨q.val,hq⟩
        let j:=(L).symm a
        change ¬j.val<k1 at hi
        let i : Fin k2:=⟨j.val-k1,by have hj:=j.isLt;omega⟩
        refine ⟨i,?_⟩
        apply Subtype.ext
        have he : Fin.natAdd k1 i=(L).symm a:=by
          apply Fin.ext
          change k1+(j.val-k1)=j.val
          omega
        change (L (Fin.natAdd k1 i)).val=q.val
        rw [he,Equiv.apply_symm_apply])

@[simp] theorem firstRootLab_germ (i : Fin k1) :
    (firstRootLab p gen cusps e h0 h1 col i).val=(L (Fin.castAdd k2 i)).val:=rfl

@[simp] theorem secondRootLab_germ (i : Fin k2) :
    (secondRootLab p gen cusps e h0 h1 col i).val=(L (Fin.natAdd k1 i)).val:=rfl

theorem first_root_side_card : Fintype.card (CarrierSide D (Fin.castSucc (root p)))=k1:=by
  simpa using Fintype.card_congr (firstRootLab p gen cusps e h0 h1 col).symm

theorem second_root_side_card : Fintype.card (CarrierSide D (Fin.last (Fintype.card (Vertex p))))=k2:=by
  simpa using Fintype.card_congr (secondRootLab p gen cusps e h0 h1 col).symm

end WP.V5.Stage1.TwoRootSkeleton
