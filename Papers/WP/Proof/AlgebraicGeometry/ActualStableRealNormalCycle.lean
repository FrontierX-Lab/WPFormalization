import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalCanonical

/-! Two opposed peripheral returns and their two direct exits fill a whole period. -/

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

theorem opposite_far {A : SL(2, ℝ)} {x : ℝ} (H : neighbors A x) :
    farTip (opposite A x) = rightTip A x - x := by
  have hu : rate (opposite A x) = rate (slide A (-x)) := by
    unfold rate traceLength
    simp only [Matrix.trace_fin_two]
    change Real.exp (-(2 * Real.arcosh (|tau (opposite A x)| / 2) / 2)) =
      Real.exp (-(2 * Real.arcosh (|tau (slide A (-x))| / 2) / 2))
    rw [tau_opposite, abs_neg]
  have he := (opposite_neighbors H).left_spec.2
  rw [hu, tau, add_comm (rate _)] at he
  have hh : opposite A x 0 0 - (rate (slide A (-x)))⁻¹ =
      rate (slide A (-x)) + A 0 0 / Real.exp (x / 2) := by
    obtain ⟨_, _, _, hf⟩ := slide_entries (back A) x
    have h : opposite A x 1 1 = -A 0 0 / Real.exp (x / 2) := by
      rw [opposite, hf, (back_entries A).2.2.2]
    rw [h, neg_div] at he
    linarith
  have hc : opposite A x 1 0 = A 1 0 * Real.exp (x / 2) := by
    rw [opposite, (slide_entries (back A) x).2.2.1, (back_entries A).2.2.1]
  rw [farTip, hu, hh, hc, rightTip]
  have ha := H.signs.1
  have hd := H.signs.2.2.1
  have hr := rate_pos (slide A (-x))
  rw [show (rate (slide A (-x)) + A 0 0 / Real.exp (x / 2)) /
      (A 1 0 * Real.exp (x / 2)) =
      (A 0 0 + Real.exp (x / 2) * rate (slide A (-x))) / A 1 0 / Real.exp x by
      rw [show Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) by
        rw [← Real.exp_add, add_halves]]
      field_simp
      ring, Real.log_div (by positivity) (Real.exp_ne_zero _), Real.log_exp]

end WP.Geometry.HyperbolicGaps.Normal
