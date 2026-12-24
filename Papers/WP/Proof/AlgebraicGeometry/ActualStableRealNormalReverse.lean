import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalDominance

/-! Reverse the oriented return and exchange the two adjacent length traces. -/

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

open WP.Geometry.HyperbolicModel.Axial.Classification

def back (A : SL(2, ℝ)) := -A⁻¹
def opposite (A : SL(2, ℝ)) (x : ℝ) := slide (back A) x
def origin (M : SL(2, ℝ)) (x : ℝ) := back (slide M (-x))

theorem back_back (A : SL(2, ℝ)) : back (back A) = A := by
  rw [back, back, specialLinear_inv_neg, inv_inv, neg_neg]

theorem opposite_origin (M : SL(2, ℝ)) (x : ℝ) : opposite (origin M x) x = M := by
  rw [opposite, origin, back_back, slide_add, neg_add_cancel, slide_zero]

theorem opposite_slide (A : SL(2, ℝ)) (x : ℝ) : slide (opposite A x) (-x) = back A := by
  rw [opposite, slide_add, add_neg_cancel, slide_zero]

theorem back_entries (A : SL(2, ℝ)) :
    back A 0 0 = -A 1 1 ∧ back A 0 1 = A 0 1 ∧
    back A 1 0 = A 1 0 ∧ back A 1 1 = -A 0 0 := by
  norm_num [back, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem back_aligned {A : SL(2, ℝ)} (h : aligned A) : aligned (back A) := by
  obtain ⟨a, b, c, d⟩ := back_entries A
  rw [aligned, a, b, c, d]
  exact ⟨neg_pos.mpr h.2.2.2, h.2.1, h.2.2.1, neg_neg_of_pos h.1⟩

theorem tau_back (A : SL(2, ℝ)) : tau (back A) = -tau A := by
  obtain ⟨a, _, _, d⟩ := back_entries A
  rw [tau, a, d, tau]
  ring

theorem tau_opposite (A : SL(2, ℝ)) (x : ℝ) :
    tau (opposite A x) = -tau (slide A (-x)) := by
  obtain ⟨a, _, _, d⟩ := back_entries A
  obtain ⟨a', _, _, d'⟩ := slide_entries (back A) x
  obtain ⟨a'', _, _, d''⟩ := slide_entries A (-x)
  rw [opposite, tau, a', d', a, d, tau, a'', d'', neg_div 2 x, Real.exp_neg, div_inv_eq_mul]
  ring

theorem opposite_neighbors {A : SL(2, ℝ)} {x : ℝ} (H : neighbors A x) :
    neighbors (opposite A x) x := by
  refine ⟨slide_aligned (back_aligned H.signs) _, H.length, ?_, ?_⟩
  · rw [tau_opposite]
    linarith [H.right]
  rw [opposite_slide, tau_back]
  linarith [H.left]

theorem origin_neighbors {A : SL(2, ℝ)} {x : ℝ} (H : neighbors A x) :
    neighbors (origin A x) x := by
  refine ⟨back_aligned (slide_aligned H.signs _), H.length, ?_, ?_⟩
  · rw [origin, tau_back]
    linarith [H.right]
  have h := tau_opposite (origin A x) x
  rw [opposite_origin] at h
  linarith [H.left]

theorem trace_back (A : SL(2, ℝ)) : traceLength (back A) = traceLength A := by
  rw [back, traceLength_neg, traceLength, Uniqueness.trace_inv]
  rfl

theorem opposite_width {A : SL(2, ℝ)} {x : ℝ} (H : neighbors A x) :
    rightTip (opposite A x) x - leftTip (opposite A x) = rightTip A x - leftTip A := by
  have he : traceLength (opposite A x) = traceLength (slide A (-x)) := by
    rw [traceLength, traceLength, Matrix.trace_fin_two, Matrix.trace_fin_two]
    change 2 * Real.arcosh (|tau (opposite A x)| / 2) =
      2 * Real.arcosh (|tau (slide A (-x))| / 2)
    rw [tau_opposite, abs_neg]
  rw [return_width (opposite_neighbors H), return_width H, he,
    opposite_slide, trace_back, add_comm (traceLength A)]

theorem opposite_tip {A : SL(2, ℝ)} {x : ℝ} (H : neighbors A x) :
    rightTip (opposite A x) x = farTip A := by
  obtain ⟨ha, _, hc, _⟩ := back_entries A
  obtain ⟨e, _, f, _⟩ := slide_entries (back A) x
  have hu : rate (back A) = rate A := by rw [rate, rate, trace_back]
  rw [rightTip, opposite_slide, hu, opposite, e, f, hc, ha, farTip]
  have hh := H.left_spec.2
  unfold tau at hh
  rw [show -A 1 1 * Real.exp (x / 2) + Real.exp (x / 2) * rate A =
    (A 0 0 - (rate A)⁻¹) * Real.exp (x / 2) by
      linear_combination -Real.exp (x / 2) * hh,
    mul_div_mul_right _ _ (Real.exp_ne_zero _)]

end WP.Geometry.HyperbolicGaps.Normal
