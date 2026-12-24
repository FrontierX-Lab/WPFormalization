import Papers.WP.Proof.Analysis.Painleve.CCH.PairRealIntegrals
import Papers.WP.Proof.Analysis.Painleve.CCH.PairVolterraSolution
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.RealDeriv

/-! The constructed radical pair satisfies the literal Volterra equation on
its positive real segment, with no branch manipulation across the cut. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory

lemma normalized_real_sqrt_hasDerivAt {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (Real.sqrt (t / ρ) : ℂ))
      ((Real.sqrt (x / ρ) : ℂ) / (2 * (x : ℂ))) x := by
  have hxρ : 0 < x / ρ := div_pos hx hρ
  have hs : Real.sqrt (x / ρ) ≠ 0 := (Real.sqrt_pos.mpr hxρ).ne'
  have hd := (Real.hasDerivAt_sqrt hxρ.ne').comp x ((hasDerivAt_id x).div_const ρ)
  have he : (1 / (2 * Real.sqrt (x / ρ))) * (1 / ρ) = Real.sqrt (x / ρ) / (2 * x) := by
    have hs2 := Real.sq_sqrt hxρ.le
    field_simp
    nlinarith [div_mul_cancel₀ x hρ.ne']
  rw [he] at hd
  simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Function.comp_def, id_eq] using hd.ofReal_comp

lemma pairRealValue_hasDerivAt {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 < x)
    {A B : ℂ → ℂ} (hA : DifferentiableAt ℂ A x) (hB : DifferentiableAt ℂ B x) :
    HasDerivAt (pairRealValue ρ A B)
      (((Real.sqrt (x / ρ) : ℂ) / (2 * (x : ℂ))) * A x +
        (Real.sqrt (x / ρ) : ℂ) * deriv A x + deriv B x) x := by
  exact ((normalized_real_sqrt_hasDerivAt hρ hx).mul hA.hasDerivAt.comp_ofReal).add hB.hasDerivAt.comp_ofReal

/-- This equation is obtained from the proved pair equations and actual integral
identities; it is not an assumption asserting the desired local form. -/
theorem pairRealValue_volterra_equation {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {k F A B : ℂ → ℂ} (hk : ContinuousOn k (closedBall (0 : ℂ) (2 * ρ)))
    (hAc : ContinuousOn A (closedBall (0 : ℂ) ρ)) (hBc : ContinuousOn B (closedBall (0 : ℂ) ρ))
    (hAa : AnalyticOnNhd ℂ A (ball (0 : ℂ) ρ)) (hBa : AnalyticOnNhd ℂ B (ball (0 : ℂ) ρ))
    (hAd : ∀ z ∈ ball (0 : ℂ) ρ, HasDerivAt A (pairAInput k A z) z)
    (hBd : ∀ z ∈ ball (0 : ℂ) ρ, z * deriv B z - (1 / 2 : ℂ) * B z = pairBInput ρ k F A B z)
    {x : ℝ} (hx : 0 < x) (hxρ : x < ρ) :
    (2 - (x : ℂ)) * ((x : ℂ) * deriv (pairRealValue ρ A B) x - (1 / 2 : ℂ) * pairRealValue ρ A B x) =
      F x - (∫ s : ℝ in ρ..x, k ((s : ℂ) - x) * pairRealValue ρ A B s) -
        ((x : ℂ) / 2) * pairRealValue ρ A B x := by
  have hm : (x : ℂ) ∈ ball (0 : ℂ) ρ := by
    simpa only [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] using hxρ
  have hd := (pairRealValue_hasDerivAt hρ hx (hAa _ hm).differentiableAt (hBa _ hm).differentiableAt).deriv
  have ha := (hAd _ hm).deriv
  have hb := hBd _ hm
  have hn := pair_denominator_ne_zero hρ1 (ball_subset_closedBall hm)
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have ha' : (2 - (x : ℂ)) * deriv A x = -(A x / 2 + pairKernelAverage k Real.sqrt A x) := by
    rw [ha, pairAInput]
    field_simp
  have hb' : (2 - (x : ℂ)) * ((x : ℂ) * deriv B x - (1 / 2 : ℂ) * B x) =
      F x - (x : ℂ) / 2 * B x - (x : ℂ) * pairKernelAverage k (fun _ => 1) B x +
      pairAnchorAverage ρ k A B x := by
    rw [hb, pairBInput, pairBLinear]
    field_simp
    ring
  have hder : (x : ℂ) * deriv (pairRealValue ρ A B) x - (1 / 2 : ℂ) * pairRealValue ρ A B x =
      (Real.sqrt (x / ρ) : ℂ) * (x : ℂ) * deriv A x + (x : ℂ) * deriv B x - (1 / 2 : ℂ) * B x := by
    rw [hd, pairRealValue]
    field_simp
    ring
  rw [pairReal_memory_decomposition hρ ⟨hx.le, hxρ.le⟩ hk hAc hBc, hder, pairRealValue]
  linear_combination (Real.sqrt (x / ρ) : ℂ) * (x : ℂ) * ha' + hb'

end WP.Analysis.PainleveBorel
