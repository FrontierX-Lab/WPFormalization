import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingBoundaryEntries

/-! The nonroot boundary of a chamber is indexed by new necks and nonroot old slots. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.External
variable {g n r : ℕ} {i : Fin n} {D E : MulticurveCutData n r}

open WP.V5.GenuineChildCut WP.V5.Local.Statements
variable {S : Fixed} {i : Fin S.n} {L : List ℝ} {D : MulticurveCutData S.n r}

namespace Star

variable (B : BoundaryList S i L) (P : Star S.g i D)
variable {v : Fin D.components}

abbrev Slot (L : List ℝ) (r : ℕ) := Fin r ⊕ Other L

def target : Slot L r → Fin D.components :=
  Sum.elim P.far (fun j => D.cuspVertex (B.get j).val)

def weight (x : PositiveLengths r) : Slot L r → ℝ :=
  Sum.elim x.val (fun j => S.L (B.get j).val)

def cuff : {t : Slot L r // P.target B t = v} → D.Boundary v
  | ⟨.inl e,h⟩ => .inr ⟨(e,(P.side e).rev),h⟩
  | ⟨.inr j,h⟩ => .inl ⟨(B.get j).val,h⟩

theorem cuff_injective : Injective (P.cuff B (v := v)) := by
  rintro ⟨e|j,h⟩ ⟨f|k,t⟩ he
  · have hu := Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj he))
    exact Subtype.ext (congrArg Sum.inl hu.1)
  · cases he
  · cases he
  have hu := Subtype.mk.inj (Sum.inl.inj he)
  exact Subtype.ext (congrArg Sum.inr (B.get.injective (Subtype.ext hu)))

theorem cuff_surjective (hv : v ≠ D.cuspVertex i) : Surjective (P.cuff B (v := v)) := by
  rintro (⟨t,ht⟩|⟨⟨e,s⟩,he⟩)
  · have hn : t ≠ i := by
      rintro rfl
      exact hv ht.symm
    let j := B.get.symm ⟨t,hn⟩
    have hj : (B.get j).val = t := congrArg Subtype.val (B.get.apply_symm_apply ⟨t,hn⟩)
    have hx : P.target B (.inr j) = v := by rw [target,Sum.elim_inr,hj,ht]
    exact ⟨⟨.inr j,hx⟩,congrArg Sum.inl (Subtype.ext hj)⟩
  rcases side_cases s (P.side e) with rfl|rfl
  · exact (hv (he.symm.trans (P.near e))).elim
  exact ⟨⟨.inl e,he⟩,rfl⟩

def cuffEquiv (hv : v ≠ D.cuspVertex i) :
    {t : Slot L r // P.target B t = v} ≃ D.Boundary v :=
  Equiv.ofBijective _ ⟨P.cuff_injective B,P.cuff_surjective B hv⟩

theorem cuff_length (x : PositiveLengths r) (s : {t : Slot L r // P.target B t = v}) :
    inherited D v S.L x.val (Fintype.equivFin (D.Boundary v) (P.cuff B s)) =
      weight B x s.val := by
  rw [inherited,Equiv.symm_apply_apply]
  rcases s with ⟨e|j,h⟩ <;> rfl

end Star
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
