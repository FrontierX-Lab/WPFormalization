import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldPair

/-! Change a contour moment to the quadratic differential in the developed waist coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Metric Set Filter MeasureTheory
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

local notation "Ω" => (2 * (π : ℂ) * Complex.I)
variable {L r R : ℝ} {U B : ℂ} {F q f G : ℂ → ℂ} {k : ℤ}

theorem waist_velocity (hG : DifferentiableOn ℂ G (ball 0 R))
    (he : ∀ u ∈ ball (0 : ℂ) R, Complex.exp (G u) = f u - U)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    HasDerivAt f ((f w - U) * deriv G w) w := by
  have h := (((hG.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.cexp).add_const U)
  rw [he w hw] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.eventually_mem hw] with u hu
  rw [he u hu,sub_add_cancel]

theorem waist_complex_contour {z : ℂ} (hL : 0 < L)
    (hR : ∀ s ∈ Icc (0 : ℝ) L, z + s ∈ ball (0 : ℂ) R)
    (hB : B ∈ ball (0 : ℂ) r) (hF : AnalyticOnNhd ℂ F (ball 0 r))
    (hf : ∀ w ∈ ball (0 : ℂ) r, w ≠ U → w ≠ B → F w = (w - B) * (w - U) * q w)
    (ho : ∀ s ∈ Icc (0 : ℝ) L, f (z + s) ∈ ball (0 : ℂ) r) (hp : f (z + L) = f z)
    (hd : ∀ s ∈ Icc (0 : ℝ) L, ‖B - U‖ < ‖f (z + s) - U‖)
    (hG : DifferentiableOn ℂ G (ball 0 R))
    (he : ∀ u ∈ ball (0 : ℂ) R, Complex.exp (G u) = f u - U)
    (hk : G (z + L) - G z = k * Ω) :
    IntervalIntegrable
      (fun s : ℝ => (f (z + s) - U) * q (f (z + s)) * deriv f (z + s)) volume 0 L ∧
      (∫ s in (0 : ℝ)..L, (f (z + s) - U) * q (f (z + s)) * deriv f (z + s)) = k * Ω * F B := by
  have hs : MapsTo (fun s : ℝ => z + s) (Icc 0 L) (ball 0 R) := fun _ h => hR _ h
  have hc : Continuous (fun s : ℝ => z + s) := continuous_const.add Complex.continuous_ofReal
  have ht : DifferentiableOn ℂ f (ball 0 R) := fun w hw =>
    (waist_velocity hG he hw).differentiableAt.differentiableWithinAt
  refine waist_pair_contour (X := fun s : ℝ => f (z + s)) (V := fun s : ℝ => deriv f (z + s))
    (D := fun s : ℝ => G (z + s)) hL hB hF hf ?_
    ((ht.deriv isOpen_ball).continuousOn.comp hc.continuousOn hs)
    ho (by simpa using hp) hd
    (hG.continuousOn.comp hc.continuousOn hs)
    (fun s h => he _ (hs h)) (by simpa using hk)
  intro s h
  have hu := (ht.differentiableAt (isOpen_ball.mem_nhds (hs h))).hasDerivAt.comp
    (s : ℂ) ((hasDerivAt_id' (s : ℂ)).const_add z)
  rw [mul_one] at hu
  exact hu.comp_ofReal

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
