import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.TorusAxialReciprocity
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCoincidentPhysicalSlide

/-! Either actual orientation of a once-crossing cuff gives the same
absolute reciprocity of the two physical length derivatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreMarking (physicalLength_conjugate)

private theorem signed_once_crossing_twist_length
    {R : CofiniteSurfaceGroup} {a : PSLAxis R.val} {D : CutSides a}
    (S : NonseparatingSides D) (b : Deck R.val)
    (ρ : Representation R) (τ : ℝ → Representation R)
    (P : SL(2, ℝ)) (hP : NormalizesImageAxis ρ a.deck P)
    (hTw : ∀ t, ∃ F : SL(2, ℝ), NonseparatingTwistRelation S ρ (τ t) F t)
    (hS : S.stableLetter = b ∨ S.stableLetter = b⁻¹) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ t, physicalLength ((τ t).hom b) =
      physicalLength (physicalAxisTranslation P (s * t) * ρ.hom b) := by
  have hWord (t : ℝ) : (τ t).hom S.stableLetter =
      physicalAxisTranslation P t * ρ.hom S.stableLetter := by
    obtain ⟨Q, hQ⟩ := hTw t
    have hSame := actual_twist_translation_eq_of_normalizations Q P _ hP.1
      (hQ.1.2.symm.trans hP.2) t
    exact hQ.2.2.trans (congrArg (fun q => q * ρ.hom S.stableLetter) hSame)
  rcases hS with h | h
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro t
    simpa only [h, one_mul] using congrArg physicalLength (hWord t)
  · refine ⟨-1, Or.inr rfl, ?_⟩
    intro t
    have he := congrArg Inv.inv (hWord t)
    rw [h, map_inv, map_inv, inv_inv, mul_inv_rev, inv_inv, ← physical_slide_inverse_time] at he
    rw [he, neg_one_mul]
    let Q := physicalAxisTranslation P (-t)
    change physicalLength (ρ.hom b * Q) = physicalLength (Q * ρ.hom b)
    have hC : ρ.hom b * Q = ρ.hom b * (Q * ρ.hom b) * (ρ.hom b)⁻¹ := by group
    rw [hC, physicalLength_conjugate]

set_option maxHeartbeats 850000 in
-- Elaborate the two actual normalized periods before comparing the scalar derivatives.
/-- The two physical derivatives have equal absolute size for either
choice of orientation of either original stable letter. -/
theorem actual_signed_torus_twist_length_absolute_reciprocity
    {R : CofiniteSurfaceGroup} {a b : PSLAxis R.val} {D : CutSides a} {E : CutSides b}
    (S : NonseparatingSides D) (T : NonseparatingSides E)
    (ρ : Representation R) (τ₀ τ₁ : ℝ → Representation R)
    (P Q : SL(2, ℝ)) (hP : NormalizesImageAxis ρ a.deck P)
    (hQ : NormalizesImageAxis ρ b.deck Q)
    (hTw₀ : ∀ t, ∃ F : SL(2, ℝ), NonseparatingTwistRelation S ρ (τ₀ t) F t)
    (hTw₁ : ∀ t, ∃ F : SL(2, ℝ), NonseparatingTwistRelation T ρ (τ₁ t) F t)
    (hS : S.stableLetter = b.deck ∨ S.stableLetter = b.deck⁻¹)
    (hT : T.stableLetter = a.deck ∨ T.stableLetter = a.deck⁻¹) :
    ∃ k m : ℝ,
      HasDerivAt (fun t : ℝ => physicalLength ((τ₀ t).hom b.deck)) k 0 ∧
      HasDerivAt (fun t : ℝ => physicalLength ((τ₁ t).hom a.deck)) m 0 ∧ |k| = |m| := by
  obtain ⟨s, hs, hRead₀⟩ := signed_once_crossing_twist_length S b.deck ρ τ₀ P hP hTw₀ hS
  obtain ⟨u, hu, hRead₁⟩ := signed_once_crossing_twist_length T a.deck ρ τ₁ Q hQ hTw₁ hT
  obtain ⟨k, hA, hB⟩ := actual_PSL_axial_insert_length_reciprocity P Q _ _ hP.1 hQ.1
  let f (t : ℝ) := physicalLength (physicalAxisTranslation P t * ρ.hom b.deck)
  let g (t : ℝ) := physicalLength (physicalAxisTranslation Q (-t) * ρ.hom a.deck)
  have hA' : HasDerivAt f k 0 := by
    simpa only [f, ← hQ.2] using hA
  have hB' : HasDerivAt g (-k) 0 := by
    simpa only [g, ← hP.2] using hB
  have hs' : HasDerivAt (fun t : ℝ => s*t) s 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul s
  have hu' : HasDerivAt (fun t : ℝ => (-u)*t) (-u) 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (-u)
  have hA₀ : HasDerivAt f k ((fun t : ℝ => s*t) 0) := by simpa only [mul_zero] using hA'
  have hB₀ : HasDerivAt g (-k) ((fun t : ℝ => (-u)*t) 0) := by simpa only [mul_zero] using hB'
  have e₀ : (fun t : ℝ => physicalLength ((τ₀ t).hom b.deck)) = fun t => f (s*t) := funext hRead₀
  have e₁ : (fun t : ℝ => physicalLength ((τ₁ t).hom a.deck)) = fun t => g ((-u)*t) := by
    funext t
    change _ = physicalLength (physicalAxisTranslation Q (-((-u)*t)) * ρ.hom a.deck)
    rw [neg_mul, neg_neg]
    exact hRead₁ t
  have hAbs (z : ℝ) (h : z = 1 ∨ z = -1) : |z| = 1 := by
    rcases h with rfl | rfl <;> norm_num
  refine ⟨k*s, (-k)*(-u), e₀.symm ▸ hA₀.comp 0 hs', e₁.symm ▸ hB₀.comp 0 hu', ?_⟩
  rw [abs_mul, abs_mul, abs_neg, abs_neg, hAbs s hs, hAbs u hu]

end WP.V5.BoundaryRelabelProposal
