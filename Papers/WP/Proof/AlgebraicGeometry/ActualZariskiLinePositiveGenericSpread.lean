import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePositiveGenericSpread

/-! The spreading theorem directly for a supplied transition cocycle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {ι : Type}
    (B K : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B]
    [Field K] [Algebra B K] [IsFractionRing B K] (p : X ⟶ Spec (CommRingCat.of B))
    [IsProper p] (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev ringRes {U V : X.Opens} (h : V ≤ U) : Γ(X, U) ⟶ Γ(X, V) :=
  X.presheaf.map (homOfLE h).op

variable
  (diag : ∀ i, ringRes (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (u i i) = 1)
  (cocycle : ∀ i j k,
    let T := O i ⊓ (O j ⊓ O k)
    ringRes (show T ≤ O i ⊓ O j from le_inf inf_le_left
      (inf_le_right.trans inf_le_left)) (u i j) *
      ringRes (show T ≤ O j ⊓ O k from inf_le_right) (u j k) =
      ringRes (show T ≤ O i ⊓ O k from le_inf inf_le_left
        (inf_le_right.trans inf_le_right)) (u i k))

/-- The genuine frames on the glued line recover the original transition
coefficients, without changing the cover or replacing the sections. -/
theorem actualOpenFrameTransition_of_gluedLine :
    (fun i j => (actualOpenFrameTransition O
      (actualZariskiGluedLine_overFrame O u diag cocycle) i j).val) = u := by
  let F := actualZariskiGluedLine_overFrame O u diag cocycle
  funext i j
  let V := O i ⊓ O j
  let hi : V ≤ O i := inf_le_left
  let hj : V ≤ O j := inf_le_right
  let a := (actualOpenFrameSections (F j) hj).symm 1
  have ha : actualOpenFrameSections (F j) hj a = 1 :=
    (actualOpenFrameSections (F j) hj).apply_symm_apply 1
  have h₁ := actualOpenFrameTransition_sections O F hi hj a
  have h₂ : actualOpenFrameSections (F i) hi a =
      ringRes (le_inf hi hj) (u i j) * actualOpenFrameSections (F j) hj a :=
    actualZariskiGluedLine_overFrame_transition O u diag cocycle hi hj a
  have h := h₁.symm.trans h₂
  rw [ha, mul_one, mul_one] at h
  change X.presheaf.map (𝟙 V).op (actualOpenFrameTransition O F i j).val =
    X.presheaf.map (𝟙 V).op (u i j) at h
  rw [op_id, X.presheaf.map_id] at h
  exact h

include diag cocycle in
/-- Positive affine coverage over the fraction field spreads to one nonempty
principal open for the original Zariski cocycle. -/
theorem exists_actualZariskiLinePositivePowerCover_over_principalOpen
    (hO : iSup O = ⊤) (h : ActualPositivePowerCover O u (pullback.fst p (Spec.algebraMap B K))) :
    ∃ a : B, a ≠ 0 ∧ ActualPositivePowerCover O u
      (pullback.fst p (Spec.algebraMap B (Localization.Away a))) := by
  have he := actualOpenFrameTransition_of_gluedLine O u diag cocycle
  rw [← he] at h ⊢
  exact exists_actualRankOnePositivePowerCover_over_principalOpen B K p O
    (actualZariskiGluedLine_overFrame O u diag cocycle) hO h

end WP.AlgebraicGeometry.MarkedCurves
