import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldContour

/-! The contour moment of a two-puncture quadratic differential. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Metric Set Filter MeasureTheory
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

local notation "Ω" => (2 * (π : ℂ) * Complex.I)

theorem waist_pair_contour {r L : ℝ} {U B : ℂ} {X V D : ℝ → ℂ} {F q : ℂ → ℂ}
    (hL : 0 < L) (hB : B ∈ ball (0 : ℂ) r) (hF : AnalyticOnNhd ℂ F (ball 0 r))
    (hf : ∀ w ∈ ball (0 : ℂ) r, w ≠ U → w ≠ B → F w = (w - B) * (w - U) * q w)
    (hx : ∀ s ∈ Icc 0 L, HasDerivAt X (V s) s) (hv : ContinuousOn V (Icc 0 L))
    (ho : ∀ s ∈ Icc 0 L, X s ∈ ball (0 : ℂ) r) (hp : X L = X 0)
    (hd : ∀ s ∈ Icc 0 L, ‖B - U‖ < ‖X s - U‖)
    (hD : ContinuousOn D (Icc 0 L)) (he : ∀ s ∈ Icc 0 L, Complex.exp (D s) = X s - U)
    {k : ℤ} (hk : D L - D 0 = k * Ω) :
    IntervalIntegrable (fun s => (X s - U) * q (X s) * V s) volume 0 L ∧
      (∫ s in (0 : ℝ)..L, (X s - U) * q (X s) * V s) = k * Ω * F B := by
  obtain ⟨G,hG,hg,hg'⟩ := waist_transfer_log hL.le hp hd hD he
  have hm (s : ℝ) (hs : s ∈ Icc 0 L) : F (X s) = (X s - B) * ((X s - U) * q (X s)) := by
    have ha : X s ≠ U := sub_ne_zero.mp ((he s hs).symm.trans_ne (Complex.exp_ne_zero _))
    have hb : X s ≠ B := sub_ne_zero.mp ((hg s hs).symm.trans_ne (Complex.exp_ne_zero _))
    rw [hf _ (ho s hs) ha hb,mul_assoc]
  rw [← hk,← hg']
  exact waist_contour (P := fun w => (w - U) * q w) hL hB hF hx hv ho hp hm hG hg

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
