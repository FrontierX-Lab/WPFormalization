import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualUniqueAxisCrossingLetter
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTorusCrossingOrientation
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Geometry.ReflectedGeodesicCrossing

/-! Once two literal primitive lifts have been aligned at their unique
crossing, both original HNN letters are their signed deck generators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.ConvexDomain (frame_axis_iff)

private theorem original_reverse_axis_period_simple
    {Γ : SurfaceGroup} (b : PSLAxis Γ)
    (hb : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period)) :
    InjOn (projection Γ ∘ (signedTranslatedPSLAxis b 1 true).axis) (Ico 0 b.period) := by
  let t₀ (t : ℝ) := if t = 0 then 0 else b.period - t
  have hT (t : ℝ) (ht : t ∈ Ico 0 b.period) : t₀ t ∈ Ico 0 b.period := by
    by_cases h : t = 0
    · simp [t₀, h, b.period_pos]
    · simp only [t₀, h, ite_false, mem_Ico]
      exact ⟨sub_nonneg.mpr ht.2.le, sub_lt_self _ (lt_of_le_of_ne ht.1 (Ne.symm h))⟩
  have hProj (t : ℝ) : projection Γ (b.axis (t₀ t)) = projection Γ (b.axis (-t)) := by
    by_cases h : t = 0
    · simp [h, t₀]
    · rw [show t₀ t = -t + b.period by simp only [t₀,h,ite_false]; ring, ← b.translates]
      exact projection_smul Γ b.deck (b.axis (-t))
  intro x hx y hy he
  have hRev : projection Γ (b.axis (-x)) = projection Γ (b.axis (-y)) := by
    change projection Γ ((↑(1 : Deck Γ) : PSL2) • b.axis (-x)) =
      projection Γ ((↑(1 : Deck Γ) : PSL2) • b.axis (-y)) at he
    simpa only [Subgroup.coe_one, one_smul] using he
  have hEq := hb (hT x hx) (hT y hy) ((hProj x).trans (hRev.trans (hProj y).symm))
  by_cases hX : x = 0 <;> by_cases hY : y = 0
  · exact hX.trans hY.symm
  · simp only [t₀, hX, hY, ite_true, ite_false] at hEq
    linarith [hy.2]
  · simp only [t₀, hX, hY, ite_true, ite_false] at hEq
    linarith [hx.2]
  · simp only [t₀, hX, hY, ite_false] at hEq
    linarith

private theorem actual_stable_letter_of_signed_crossing
    {Γ : SurfaceGroup} {a b : PSLAxis Γ} (D : CutSides a)
    (ha : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period))
    (hOne : ((projection Γ '' range a.axis) ∩ (projection Γ '' range b.axis)).Subsingleton)
    (t α : ℝ) (ht : b.axis t ∈ axisWall a) (hα : α ≠ 0)
    (hSign : ∀ u : ℝ, ∃ c > (0 : ℝ), (D.normalization⁻¹ • b.axis u).re = c * α * (u - t)) :
    ∃ S : NonseparatingSides D, S.stableLetter = b.deck ∨ S.stableLetter = b.deck⁻¹ := by
  rcases lt_or_gt_of_ne hα with hNeg | hPos
  · let b' := signedTranslatedPSLAxis b 1 true
    have hRead (u : ℝ) : b'.axis u = b.axis (-u) := by
      change (1 : PSL2) • b.axis (-u) = _
      exact one_smul _ _
    have hRange : range b'.axis = range b.axis := by
      rw [signedTranslatedPSLAxis_range]
      simp only [Subgroup.coe_one, one_smul, image_id']
    have hDir : (∀ u < -t, (D.normalization⁻¹ • b'.axis u).re < 0) ∧
        ∀ u > -t, 0 < (D.normalization⁻¹ • b'.axis u).re := by
      constructor
      · intro u hu
        obtain ⟨c, hc, hCu⟩ := hSign (-u)
        rw [hRead, hCu]
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hNeg) (by linarith)
      · intro u hu
        obtain ⟨c, hc, hCu⟩ := hSign (-u)
        rw [hRead, hCu]
        exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hc hNeg) (by linarith)
    obtain ⟨S, hS⟩ := actual_unique_positive_axis_crossing_stable_letter D b' ha
      (original_reverse_axis_period_simple b hb) (by rwa [hRange]) (-t)
      (by rwa [hRead, neg_neg]) hDir
    refine ⟨S, Or.inr (hS.trans ?_)⟩
    change (1 : Deck Γ) * b.deck⁻¹ * (1 : Deck Γ)⁻¹ = b.deck⁻¹
    simp
  · have hDir : (∀ u < t, (D.normalization⁻¹ • b.axis u).re < 0) ∧
        ∀ u > t, 0 < (D.normalization⁻¹ • b.axis u).re := by
      constructor
      · intro u hu
        obtain ⟨c, hc, hCu⟩ := hSign u
        rw [hCu]
        exact mul_neg_of_pos_of_neg (mul_pos hc hPos) (sub_neg.mpr hu)
      · intro u hu
        obtain ⟨c, hc, hCu⟩ := hSign u
        rw [hCu]
        exact mul_pos (mul_pos hc hPos) (sub_pos.mpr hu)
    obtain ⟨S, hS⟩ := actual_unique_positive_axis_crossing_stable_letter D b ha hb hOne t ht hDir
    exact ⟨S, Or.inl hS⟩

/-- The same actual aligned lifts supply both signed stable letters of the
original singleton cut presentations. -/
theorem actual_aligned_once_crossing_stable_letters
    {Γ : SurfaceGroup} {a b : PSLAxis Γ} (D : CutSides a) (E : CutSides b)
    (ha : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period))
    (hOne : ((projection Γ '' range a.axis) ∩ (projection Γ '' range b.axis)).Subsingleton)
    (s t : ℝ) (hMeet : a.axis s = b.axis t) :
    ∃ (S : NonseparatingSides D) (T : NonseparatingSides E),
      (S.stableLetter = b.deck ∨ S.stableLetter = b.deck⁻¹) ∧
      (T.stableLetter = a.deck ∨ T.stableLetter = a.deck⁻¹) := by
  have hAway : ∃ u : ℝ, (D.normalization⁻¹ • b.axis u).re ≠ 0 := by
    by_contra! h
    have hSub (u : ℝ) : b.axis u ∈ range a.axis := by
      have hR : range a.axis = range (conjugateAxis D.normalization) := by
        rw [show a.axis = conjugateAxis D.normalization from funext D.normalizedAxis]
      rw [hR]
      exact (frame_axis_iff D.normalization _).mpr (h u)
    have hP (u : ℝ) : projection Γ (b.axis u) ∈
        (projection Γ '' range a.axis) ∩ (projection Γ '' range b.axis) :=
      ⟨mem_image_of_mem _ (hSub u), mem_image_of_mem _ (mem_range_self u)⟩
    exact (half_pos b.period_pos).ne' (hb ⟨le_rfl,b.period_pos⟩
      ⟨(half_pos b.period_pos).le,half_lt_self b.period_pos⟩ (hOne (hP 0) (hP _))).symm
  obtain ⟨α, β, hαβ, hα, hβ⟩ := actual_crossing_axes_opposite_signed_motion D E s t hMeet hAway
  have hα₀ : α ≠ 0 := fun h => by rw [h, zero_mul] at hαβ; exact (lt_irrefl _ hαβ)
  have hβ₀ : β ≠ 0 := fun h => by rw [h, mul_zero] at hαβ; exact (lt_irrefl _ hαβ)
  obtain ⟨S, hS⟩ := actual_stable_letter_of_signed_crossing D ha hb hOne t α
    (hMeet ▸ mem_range_self s) hα₀ hα
  obtain ⟨T, hT⟩ := actual_stable_letter_of_signed_crossing E hb ha
    (inter_comm _ _ ▸ hOne) s β (hMeet.symm ▸ mem_range_self t) hβ₀ hβ
  exact ⟨S, T, hS, hT⟩

end WP.V5.BoundaryRelabelProposal
