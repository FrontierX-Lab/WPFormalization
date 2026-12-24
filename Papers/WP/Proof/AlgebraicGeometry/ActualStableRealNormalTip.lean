import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalLink

/-! A normalized left tip is the smallest limiting endpoint among positive-trace translates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods

variable {A : SL(2, ℝ)} {x : ℝ}

theorem tip_at (ha : aligned A) (h : 2 ≤ tau A) :
    ldiff A (leftTip A) = rate A ∧ 0 < A 0 0 - rate A := by
  obtain ⟨hu, _⟩ := rate_spec (h.trans (le_abs_self _))
  unfold tau at h
  have h₁ : 0 < A 0 0 - rate A := by linarith [ha.2.2.2]
  refine ⟨?_, h₁⟩
  rw [ldiff, leftTip, Real.exp_log (div_pos h₁ ha.2.2.1),
    mul_div_cancel₀ _ ha.2.2.1.ne', sub_sub_cancel]

theorem compare_tip (ha : aligned A) (h : 2 ≤ tau A)
    {t : ℝ} (ht : t < 0) (h' : 2 ≤ tau (slide A t)) : leftTip (slide A t) < leftTip A := by
  have h₁ := slide_aligned ha t
  have hu := (tip_at ha h).1
  have hv := (tip_at h₁ h').1
  have hs : tau (slide A t) < tau A :=
    by simpa only [slide_zero] using tau_slide_strict ha ht
  have hi := rate_anti (h'.trans (le_abs_self _))
    (show |tau (slide A t)| ≤ |tau A| by
      rw [abs_of_nonneg (by linarith : 0 ≤ tau (slide A t))]
      exact hs.le.trans (le_abs_self _))
  have h₂ : ldiff (slide A t) (leftTip A) < rate (slide A t) := by
    rw [ldiff_slide, hu]
    exact (mul_lt_of_lt_one_right (rate_pos A)
      (Real.exp_lt_one_iff.mpr (by linarith))).trans_le hi
  rw [← hv, ldiff, ldiff, sub_lt_sub_iff_left, mul_lt_mul_iff_right₀ h₁.2.2.1,
    Real.exp_lt_exp] at h₂
  exact h₂

theorem tips_lt (H : neighbors A x) : leftTip A < rightTip A x := by
  have hc := H.signs.2.2.1
  apply Real.log_lt_log (div_pos (left_pos H).1 hc)
  apply div_lt_div_of_pos_right _ hc
  exact (sub_lt_self _ (rate_pos _)).trans
    (lt_add_of_pos_right _ (mul_pos (Real.exp_pos _) (rate_pos _)))

theorem normalized_tip (ha : aligned A) (h : 2 ≤ tau A)
    {t : ℝ} (H : neighbors (slide A t) x) (ht : ∃ k : ℤ, t = k * x) :
    leftTip (slide A t) ≤ leftTip A ∧
      (leftTip A ≤ leftTip (slide A t) → t = 0) := by
  rcases lt_trichotomy t 0 with h₀|h₀|h₀
  · have hl := compare_tip ha h h₀ H.left
    exact ⟨hl.le, fun e => (hl.not_ge e).elim⟩
  · simp only [h₀, slide_zero, le_refl, implies_true, and_self]
  obtain ⟨k, rfl⟩ := ht
  have hk : (0 : ℝ) < k := pos_of_mul_pos_left h₀ H.length.le
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt (Int.cast_pos.mp hk)
  have hb : 0 ≤ k * x + -x := by nlinarith [H.length]
  have hl := (tau_slide_strict ha).monotone hb
  rw [slide_zero] at hl
  have hr := H.right
  rw [slide_add] at hr
  linarith

end WP.Geometry.HyperbolicGaps.Normal
