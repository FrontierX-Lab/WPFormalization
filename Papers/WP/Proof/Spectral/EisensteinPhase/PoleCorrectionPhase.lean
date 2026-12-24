import Papers.WP.Proof.Spectral.EisensteinPhase.FinitePoleCorrection
import Papers.WP.Proof.Spectral.EisensteinPhase.HalfPlanePolynomialGrowth
import Papers.WP.Proof.Spectral.EisensteinPhase.ContractiveBoundaryDerivative

/-! The corrected holomorphic determinant is contractive, which gives a
nonnegative continuous logarithmic derivative term at the boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter
open scoped Topology BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

theorem phase_decomposition_of_pole_correction
    (φ F : ℂ → ℂ) (n : ℕ) {M : ℕ} (p : Fin M → ℝ) (hp : ∀ j, (1 / 2 : ℝ) < p j)
    (hC : ∀ r, AnalyticAt ℂ φ (criticalBoundaryPoint r) ∧ ‖φ (criticalBoundaryPoint r)‖ = 1)
    (hF : ∀ z : ℂ, (1 / 2 : ℝ) ≤ z.re → AnalyticAt ℂ F z)
    (hAgree : ∀ z : ℂ, (1 / 2 : ℝ) ≤ z.re → AnalyticAt ℂ φ z →
      F =ᶠ[𝓝 z] (fun w => realPoleProduct p w * φ w))
    (B : ℝ) (hB : 0 ≤ B)
    (hGrowth : ∀ z : ℂ, 0 < z.re → ‖F (z + 1 / 2)‖ ≤ B * (1 + ‖z‖) ^ (3 * n) / z.re ^ n)
    (hAxis : IsBoundedUnder (· ≤ ·) atTop (fun x : ℝ => ‖F ((x : ℂ) + 1 / 2)‖)) :
    ∃ S : ℝ → ℝ, Continuous S ∧ (∀ r, 0 ≤ S r) ∧ ∀ r,
      -(logDeriv φ (criticalBoundaryPoint r)).re = S r -
        ∑ j, 2 * (p j - 1 / 2) / ((p j - 1 / 2) ^ 2 + r ^ 2) := by
  let f (z : ℂ) := F (z+1/2)
  have hMove (z : ℂ) : Complex.re (z+(1/2:ℂ))=Complex.re z+1/2 := by
    norm_num [Complex.add_re,Complex.div_re,Complex.normSq_apply]
  have hf (z : ℂ) (hz : 0≤Complex.re z) : AnalyticAt ℂ f z := by
    have hT : AnalyticAt ℂ (fun w : ℂ => w+(1/2:ℂ)) z := analyticAt_id.add analyticAt_const
    exact (hF _ (by rw [hMove]; exact le_add_of_nonneg_left hz)).comp
      (f := fun w : ℂ => w+(1/2:ℂ)) hT
  have hClos : closure {z : ℂ | 0<Complex.re z} ⊆ {z : ℂ | 0≤Complex.re z} :=
    closure_minimal (fun z hz => (show 0<Complex.re z from hz).le)
      (isClosed_le continuous_const Complex.continuous_re)
  have hfOn : DiffContOnCl ℂ f {z | 0<Complex.re z} :=
    ⟨fun z hz => (hf z (show 0<Complex.re z from hz).le).differentiableAt.differentiableWithinAt,
      fun z hz => (hf z (hClos hz)).continuousAt.continuousWithinAt⟩
  have hBoundaryEq (r : ℝ) : f ((r:ℂ)*Complex.I)=F (criticalBoundaryPoint r) := by
    simp [f,criticalBoundaryPoint,add_comm]
  have hUnit (r : ℝ) : ‖F (criticalBoundaryPoint r)‖=1 := by
    rw [(hAgree _ (criticalBoundaryPoint_re r).ge (hC r).1).eq_of_nhds,norm_mul,
      realPoleProduct_norm_boundary p hp r,(hC r).2,mul_one]
  have hfUnit (r : ℝ) : ‖f ((r:ℂ)*Complex.I)‖=1 := by rw [hBoundaryEq,hUnit]
  have hBound (z : ℂ) (hz : 0≤Complex.re z) : ‖f z‖≤1 :=
    norm_le_one_right_half_plane_of_interior_distance_bound f hfOn B hB (3*n) n
      hGrowth hAxis (fun r => (hfUnit r).le) hz
  let S (r : ℝ) := -(logDeriv F (criticalBoundaryPoint r)).re
  have hS (r : ℝ) : 0≤S r := by
    let z := (r:ℂ)*Complex.I
    have hz : Complex.re z=0 := by simp [z,Complex.mul_re]
    have hD : HasDerivAt (fun w : ℂ => w+(1/2:ℂ)) 1 z := (hasDerivAt_id' z).add_const _
    have hFa : AnalyticAt ℂ F (z+1/2) := hF _ (by rw [hMove,hz,zero_add])
    have hDf : deriv f z = deriv F (criticalBoundaryPoint r) := by
      have h₀ : HasDerivAt F (deriv F (z+1/2)) (z+1/2) := hFa.differentiableAt.hasDerivAt
      have h₁ : HasDerivAt f (deriv F (z+1/2)*1) z := h₀.comp z hD
      simpa only [mul_one,z,criticalBoundaryPoint,add_comm] using h₁.deriv
    have hn := nonpositive_logarithmic_derivative_of_right_contractive f z hz
      (hf z hz.ge).differentiableAt (hfUnit r) hBound
    change (deriv f z / f ((r : ℂ) * Complex.I)).re ≤ 0 at hn
    rw [hDf,hBoundaryEq r] at hn
    exact neg_nonneg.mpr hn
  have hNonzero (r : ℝ) : F (criticalBoundaryPoint r)≠0 :=
    norm_ne_zero_iff.mp (by rw [hUnit]; norm_num)
  have hSC : Continuous S := by
    apply continuous_iff_continuousAt.mpr
    intro r
    have hBdy : Continuous criticalBoundaryPoint := by unfold criticalBoundaryPoint; fun_prop
    have hA : AnalyticAt ℂ F (criticalBoundaryPoint r) := hF _ (criticalBoundaryPoint_re r).ge
    have hn : ContinuousAt (fun t => deriv F (criticalBoundaryPoint t)) r :=
      hA.deriv.continuousAt.comp hBdy.continuousAt
    have hd : ContinuousAt (fun t => F (criticalBoundaryPoint t)) r :=
      hA.continuousAt.comp hBdy.continuousAt
    exact (Complex.continuous_re.continuousAt.comp (hn.div hd (hNonzero r))).neg
  refine ⟨S,hSC,hS,fun r => ?_⟩
  let z := criticalBoundaryPoint r
  have hz : (1/2:ℝ)≤Complex.re z := (criticalBoundaryPoint_re r).ge
  have hP : AnalyticAt ℂ (realPoleProduct p) z := realPoleProduct_analyticAt p hp hz
  have hPN : realPoleProduct p z≠0 := norm_ne_zero_iff.mp (by
    change ‖realPoleProduct p (criticalBoundaryPoint r)‖ ≠ 0
    rw [realPoleProduct_norm_boundary p hp r]
    exact one_ne_zero)
  have hφN : φ z≠0 := norm_ne_zero_iff.mp (by
    change ‖φ (criticalBoundaryPoint r)‖ ≠ 0
    rw [(hC r).2]
    exact one_ne_zero)
  have hLog : logDeriv F z = logDeriv (realPoleProduct p) z + logDeriv φ z := by
    have he : F =ᶠ[𝓝 z] realPoleProduct p * φ := hAgree _ hz (hC r).1
    rw [(logDeriv_congr_nhds he).eq_of_nhds]
    exact logDeriv_mul z hPN hφN hP.differentiableAt (hC r).1.differentiableAt
  have hRe := congrArg Complex.re hLog
  change (logDeriv F z).re = (logDeriv (realPoleProduct p) (criticalBoundaryPoint r) + logDeriv φ z).re at hRe
  rw [Complex.add_re,real_logDeriv_realPoleProduct_boundary p hp r] at hRe
  change -(logDeriv φ z).re = -(logDeriv F z).re -
      ∑ j, 2*(p j-1/2)/((p j-1/2)^2+r^2)
  linarith only [hRe]

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase
