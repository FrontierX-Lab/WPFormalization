import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.InitialEulerLogAssembly
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.InitialGreenHyperbolicEuler
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalPantsSpectralPolynomial
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! An analytic regularized trace needs the actual Green equality only on
the real initial ray. The frozen normalized targets then follow by analytic
identity and the original right-half-plane logarithmic derivative assembly. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set WP.V5.Spectral.ModelZeta
open scoped NNReal _root_.Topology

namespace WP.V5.Spectral.SchulzeExact

private theorem actual_edge_factor_initial_analytic_nonzero (s : ℝ≥0)
    (z : ℂ) (hz : 1 < z.re) :
    AnalyticAt ℂ (sourceEdgeFactor s) z ∧ sourceEdgeFactor s z ≠ 0 := by
  by_cases hs : s = 0
  · have hE : sourceEdgeFactor s = fun _ => (1 : ℂ) := by
      funext q
      simp [sourceEdgeFactor,hs]
    rw [hE]
    exact ⟨analyticAt_const,one_ne_zero⟩
  · have hp : 0 < (s : ℝ) :=
      lt_of_le_of_ne s.property (fun h => hs (Subtype.ext h.symm))
    have hE : sourceEdgeFactor s = waistFactor (s : ℝ) :=
      funext fun q => by simp [sourceEdgeFactor,hs]
    rw [hE]
    have hRe : z ∈ rightHalfPlane 0 := zero_lt_one.trans hz
    exact ⟨((waist_factor_differentiableOn _ hp).analyticOnNhd
      (rightHalfPlane_isOpen _)) z hRe,waist_factor_ne_zero _ hp z hRe⟩

/-- The actual original Green term on the real initial line after both
the literal short factor and the full actual spectral poles are removed. -/
def actualInitialGreenRegularLogTrace (F : NormalSourceFamily) (s : ℝ≥0) (r : ℝ) : ℂ :=
  (((2 * r - 1) * (actualHyperbolicGreenMass s r).toReal : ℝ) : ℂ) -
    logDeriv (sourceEdgeFactor s) (r : ℂ) -
      logDeriv (fullSmallSpectralPolynomial F s) (r : ℂ)

set_option maxHeartbeats 850000 in
-- Elaborating the original Euler and exact spectral factors needs a larger heartbeat limit.
/-- A jointly continuous right-half-plane holomorphic trace extending the
exact real Green quantity yields both original frozen Schulze targets. -/
theorem schulze_targets_of_literal_regular_green_trace
    (F : NormalSourceFamily) (L : ℝ≥0 → ℂ → ℂ)
    (hA : ∀ s, AnalyticOnNhd ℂ (L s) (rightHalfPlane (1 / 2)))
    (hC : ContinuousOn (fun p : ℝ≥0 × ℂ => L p.1 p.2)
      {p | p.2 ∈ rightHalfPlane (1 / 2)})
    (hG : ∀ s (r : ℝ), 1 < r → L s (r : ℂ) = actualInitialGreenRegularLogTrace F s r) :
    JointNormalizedContinuityTarget ∧ FullSmallRegularizationTarget F := by
  let e (s : ℝ≥0) (z : ℂ) := actualEulerProduct s z / sourceEdgeFactor s z
  let E (s : ℝ≥0) (z : ℂ) := actualEulerProduct s z /
    (sourceEdgeFactor s z * fullSmallSpectralPolynomial F s z)
  have hEE (s : ℝ≥0) : E s = fun z => e s z / fullSmallSpectralPolynomial F s z := by
    funext z
    dsimp only [E,e]
    exact (div_div ..).symm
  have heA (s : ℝ≥0) (z : ℂ) (hz : z ∈ rightHalfPlane 1) :
      AnalyticAt ℂ (e s) z ∧ e s z ≠ 0 := by
    obtain ⟨hS,hSN⟩ := actual_edge_factor_initial_analytic_nonzero s z hz
    exact ⟨(actual_euler_analytic s z hz).div hS hSN,
      div_ne_zero (actual_euler_ne_zero s z hz) hSN⟩
  have hEA (s : ℝ≥0) (z : ℂ) (hz : z ∈ rightHalfPlane 1) :
      AnalyticAt ℂ (E s) z ∧ E s z ≠ 0 := by
    have hP := actual_normal_full_small_spectral_polynomial_analytic F s z
    have hPN := actual_normal_full_small_spectral_polynomial_euler_ne_zero F s z hz
    obtain ⟨he,heN⟩ := heA s z hz
    rw [hEE]
    exact ⟨he.div hP hPN,div_ne_zero heN hPN⟩
  have hEqReal (s : ℝ≥0) (r : ℝ) (hr : 1 < r) :
      L s (r : ℂ) = logDeriv (E s) (r : ℂ) := by
    let z := (r : ℂ)
    have hz : z ∈ rightHalfPlane 1 := hr
    obtain ⟨he,heN⟩ := heA s z hz
    have hP := actual_normal_full_small_spectral_polynomial_analytic F s z
    have hPN := actual_normal_full_small_spectral_polynomial_euler_ne_zero F s z hz
    change L s z = logDeriv (E s) z
    rw [hG s r hr,hEE,logDeriv_fun_div z heN hPN he.differentiableAt hP.differentiableAt]
    unfold actualInitialGreenRegularLogTrace e
    rw [actual_initial_normalized_logDeriv_eq_hyperbolic_green_mass s r hr]
  have hEq (s : ℝ≥0) : EqOn (L s) (logDeriv (E s)) (rightHalfPlane 1) := by
    have hTwo : (2 : ℂ) ∈ rightHalfPlane 1 := by change (1 : ℝ) < 2; norm_num
    have hAN : AnalyticOnNhd ℂ (L s) (rightHalfPlane 1) :=
      (hA s).mono fun _ h => (by norm_num : (1 / 2 : ℝ) ≤ 1).trans_lt h
    have hAN' : AnalyticOnNhd ℂ (logDeriv (E s)) (rightHalfPlane 1) := by
      intro z hz
      obtain ⟨he,hN⟩ := hEA s z hz
      change AnalyticAt ℂ (fun w => deriv (E s) w / E s w) z
      exact he.deriv.div he hN
    apply hAN.eqOn_of_preconnected_of_frequently_eq hAN'
      (convex_halfSpace_re_gt 1).isPreconnected hTwo
    have hCast : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa only [Complex.ofReal_ofNat] using
          (Complex.continuous_ofReal.continuousAt (x := (2 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        have hR : 2 < r := hr
        change (r : ℂ) ≠ (2 : ℂ)
        intro he
        exact hR.ne' (by exact_mod_cast he)
    apply hCast.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hEqReal s r ((by norm_num : (1 : ℝ) < 2).trans hr)
  apply schulze_targets_of_trace_and_spectrum F L (actual_normal_full_small_spectral_data F).1
    (actual_normal_full_small_spectral_polynomial_continuous F).continuousOn hA hC
  intro s z hz
  obtain ⟨he,hN⟩ := hEA s z hz
  have hValue : L s z * E s z = deriv (E s) z := by
    rw [hEq s hz,logDeriv_apply,div_mul_cancel₀ _ hN]
  rw [hValue]
  exact he.differentiableAt.hasDerivAt

end WP.V5.Spectral.SchulzeExact
