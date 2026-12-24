import Papers.WP.Proof.Tight.JointTightFilledStable

/-! Extend the cut by a labelled assignment.  The original protected labels
and the cut flags precede the newly assigned free boundaries on each child. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightAssigned
open External Function

variable {p n k : ℕ} (D : MulticurveCutData p k) (a : Fin n → Fin D.components)

def extend : MulticurveCutData (p+n) k :=
  ⟨D.components, D.genus, Fin.append D.cuspVertex a, D.edgeVertex⟩

theorem fill_extend : TightFilledStable.fill (extend D a) = D := by
  unfold TightFilledStable.fill extend
  simp only [Fin.append_left]

variable (c : Fin D.components)

abbrev Added := {i : Fin n // a i = c}

def embed : D.Boundary c → (extend D a).Boundary c
  | .inl b => .inl ⟨b.val.castAdd n, by simpa [extend] using b.property⟩
  | .inr e => .inr e

def join : D.Boundary c ⊕ Added D a c → (extend D a).Boundary c
  | .inl b => embed D a c b
  | .inr i => .inl ⟨i.val.natAdd p, by simpa [extend] using i.property⟩

lemma join_bijective : Bijective (join D a c) := by
  constructor
  · rintro ((b | e) | i) ((d | f) | j) h
    · have he : b.val.castAdd n = d.val.castAdd n :=
        congrArg Subtype.val (Sum.inl.inj h)
      have hn := congrArg (fun z : Fin (p + n) => z.val) he
      exact congrArg Sum.inl (congrArg Sum.inl (Subtype.ext (Fin.ext hn)))
    · cases h
    · have he : b.val.castAdd n = j.val.natAdd p :=
        congrArg Subtype.val (Sum.inl.inj h)
      have hn : b.val.val = p + j.val.val := congrArg Fin.val he
      omega
    · cases h
    · exact congrArg Sum.inl (congrArg Sum.inr (Sum.inr.inj h))
    · cases h
    · have he : i.val.natAdd p = d.val.castAdd n :=
        congrArg Subtype.val (Sum.inl.inj h)
      have hn : p + i.val.val = d.val.val := congrArg Fin.val he
      omega
    · cases h
    · have he : i.val.natAdd p = j.val.natAdd p :=
        congrArg Subtype.val (Sum.inl.inj h)
      have hn : p + i.val.val = p + j.val.val := congrArg Fin.val he
      exact congrArg Sum.inr (Subtype.ext (Fin.ext (Nat.add_left_cancel hn)))
  · rintro (⟨i, hi⟩ | e)
    · induction i using Fin.addCases with
      | left b => exact ⟨.inl (.inl ⟨b, by simpa [extend] using hi⟩), rfl⟩
      | right i => exact ⟨.inr ⟨i, by simpa [extend] using hi⟩, rfl⟩
    exact ⟨.inl (.inr e), rfl⟩

def order : Fin (D.boundaryCount c + D.assignedCount a c) ≃
    Fin ((extend D a).boundaryCount c) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Fintype.equivFin (D.Boundary c)).symm
      (Fintype.equivFin (Added D a c)).symm).trans
        ((Equiv.ofBijective (join D a c) (join_bijective D a c)).trans
          (Fintype.equivFin ((extend D a).Boundary c))))

lemma order_first (d : Fin (D.boundaryCount c)) :
    order D a c (d.castAdd (D.assignedCount a c)) =
      Fintype.equivFin ((extend D a).Boundary c) (embed D a c
        ((Fintype.equivFin (D.Boundary c)).symm d)) := by
  rw [order, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  rfl

lemma order_last (d : Fin (D.assignedCount a c)) :
    order D a c (d.natAdd (D.boundaryCount c)) =
      Fintype.equivFin ((extend D a).Boundary c) (join D a c
        (.inr ((Fintype.equivFin (Added D a c)).symm d))) := by
  rw [order, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

lemma identify (L : Fin p → ℝ) (K : Fin n → ℝ) (x : Fin k → ℝ) :
    inheritedCutLengths (extend D a) c (Fin.append L K) x ∘ order D a c =
      Fin.append (D.tightProtectedLengths L x c) (D.assignedLengths a K c) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [comp_apply, order_first, inheritedCutLengths, Equiv.symm_apply_apply, Fin.append_left]
    unfold MulticurveCutData.tightProtectedLengths
    cases (Fintype.equivFin (D.Boundary c)).symm i with
    | inl b => exact Fin.append_left L K b.val
    | inr e => rfl
  | right i =>
    rw [comp_apply, order_last, inheritedCutLengths, Equiv.symm_apply_apply, Fin.append_right]
    exact Fin.append_right L K ((Fintype.equivFin (Added D a c)).symm i).val

theorem stable (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c)) :
    Stable ((extend D a).genus c) ((extend D a).boundaryCount c) := by
  have he : (extend D a).boundaryCount c = D.boundaryCount c + D.assignedCount a c := by
    simpa using Fintype.card_congr (order D a c).symm
  rw [he]
  have h := hs c
  change Stable (D.genus c) _
  unfold Stable at *
  omega

end WP.V5.GenuineChildCut.TightAssigned
end
