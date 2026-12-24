import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedWeakCoordinateChange
import Papers.WP.Proof.Geometry.ActualFermiNeumann.WeakCoordinateChangeAnalysis
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A compact convolution uses only the original weak gradient near the point of evaluation. -/

noncomputable section
set_option autoImplicit false

open Function Set Filter MeasureTheory
open scoped ContDiff Convolution Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

private theorem eventuallyEq_kernelSmooth_of_eqOn_ball {f g : Plane → ℂ} {k : Plane → ℝ}
    {p : Plane} {ρ δ : ℝ} (hδ : 0 < δ) (hk : support k ⊆ Metric.ball 0 ρ)
    (hEq : EqOn f g (Metric.ball p (ρ + δ))) :
    kernelSmooth k f =ᶠ[𝓝 p] kernelSmooth k g := by
  filter_upwards [Metric.ball_mem_nhds p hδ] with q hq
  change (∫ t : Plane, k t • f (q - t)) = ∫ t : Plane, k t • g (q - t)
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : k t = 0
  · simp [ht]
  have hT : ‖t‖ < ρ := by simpa only [Metric.mem_ball, dist_zero_right] using hk ht
  have hQ : ‖q - p‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hq
  have hQT : q - t ∈ Metric.ball p (ρ + δ) := by
    rw [Metric.mem_ball, dist_eq_norm, show q - t - p = q - p - t by abel]
    exact (norm_sub_le _ _).trans_lt (by linarith only [hT, hQ])
  rw [hEq hQT]

theorem kernelSmooth_local_weakGradient {Ω : Set Plane} (hΩ : IsOpen Ω)
    {f gx gy F X Y : Plane → ℂ} (h : WeakGradientOn Ω f gx gy)
    {k : Plane → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k) (hkc : HasCompactSupport k)
    {p : Plane} {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ < R) (hB : Metric.closedBall p R ⊆ Ω)
    (hSupp : support k ⊆ Metric.ball 0 ρ)
    (hF : EqOn F f Ω) (hX : EqOn X gx Ω) (hY : EqOn Y gy Ω) :
    fderiv ℝ (kernelSmooth k F) p (1, 0) = kernelSmooth k X p ∧
      fderiv ℝ (kernelSmooth k F) p (0, 1) = kernelSmooth k Y p := by
  let δ := (R - ρ) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hR)
  have hr : ρ + δ < R := by dsimp [δ]; linarith
  let ψ : ContDiffBump p := ⟨ρ + δ, R, add_pos hρ hδ, hr⟩
  have hψs : tsupport (ψ : Plane → ℝ) ⊆ Ω := by rw [ψ.tsupport_eq]; exact hB
  let u : Plane → ℂ := fun q => f q * (ψ q : ℂ)
  let ux : Plane → ℂ := fun q => gx q * (ψ q : ℂ) + f q * (testX ψ q : ℂ)
  let uy : Plane → ℂ := fun q => gy q * (ψ q : ℂ) + f q * (testY ψ q : ℂ)
  have hw : WeakGradientOn univ u ux uy :=
    weakGradientOn_smooth_compact_mul hΩ h ψ ψ.contDiff ψ.hasCompactSupport hψs
  have hψ (q : Plane) (hq : q ∈ Metric.ball p (ρ + δ)) :
      ψ q = 1 ∧ fderiv ℝ (ψ : Plane → ℝ) q = 0 := by
    have he := ψ.eventuallyEq_one_of_mem_ball hq
    exact ⟨he.eq_of_nhds, he.fderiv_eq.trans (by simp)⟩
  have hBall : Metric.ball p (ρ + δ) ⊆ Ω :=
    (Metric.ball_subset_ball hr.le).trans (Metric.ball_subset_closedBall.trans hB)
  have hU : EqOn F u (Metric.ball p (ρ + δ)) := fun q hq => by
    rw [hF (hBall hq)]
    simp [u, (hψ q hq).1]
  have hUX : EqOn X ux (Metric.ball p (ρ + δ)) := fun q hq => by
    rw [hX (hBall hq)]
    simp [ux, testX, (hψ q hq).1, (hψ q hq).2]
  have hUY : EqOn Y uy (Metric.ball p (ρ + δ)) := fun q hq => by
    rw [hY (hBall hq)]
    simp [uy, testY, (hψ q hq).1, (hψ q hq).2]
  have hd : fderiv ℝ (kernelSmooth k F) p = fderiv ℝ (kernelSmooth k u) p :=
    (eventuallyEq_kernelSmooth_of_eqOn_ball hδ hSupp hU).fderiv_eq
  have hx := (eventuallyEq_kernelSmooth_of_eqOn_ball hδ hSupp hUX).eq_of_nhds
  have hy := (eventuallyEq_kernelSmooth_of_eqOn_ball hδ hSupp hUY).eq_of_nhds
  obtain ⟨hDX, hDY⟩ := kernelSmooth_weakGradient u ux uy hw k hk hkc
  exact ⟨by rw [hd, hDX, hx], by rw [hd, hDY, hy]⟩

end WP.V5.Stage1.FermiCollar
