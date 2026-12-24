import Papers.WP.Proof.Analysis.Painleve.GIKM.BorelNormalizedConnection
import Papers.WP.Proof.Analysis.Painleve.Borel.NativeBorelDifferential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! An exact integrating-factor identity for the actual native Borel
regular-singular equation. This is a genuine finite integral reduction,
without any numerical connection coefficient premise. -/
noncomputable section
namespace WP.Analysis.PainleveConnectionValue
open Complex Set Filter MeasureTheory PainleveBorel
open WP.External.PainleveAnalytic
open scoped Topology

lemma sin_mem_borelSlit {θ : ℝ} (hlo : -Real.pi / 2 < θ) (hhi : θ < Real.pi / 2) :
    (Real.sin θ : ℂ) ∈ borelSlit := by
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, hhi⟩
  have hs := Real.sin_sq_add_cos_sq θ
  have habs : |Real.sin θ| < 1 := by rw [abs_lt]; constructor <;> nlinarith
  exact Or.inr (by simpa only [Complex.ofReal_re] using habs)

def borelTrigFlux (θ : ℝ) : ℂ := (Real.cos θ : ℂ) * slitBorelH (Real.sin θ : ℂ)

def borelTrigForcing (θ : ℝ) : ℂ :=
  (588 / 1875 : ℂ) * (Real.sin θ : ℂ) ^ 2 +
    (1 / 2 : ℂ) * segmentConvolution slitBorelH (deriv slitBorelH) (Real.sin θ : ℂ)

lemma borelTrigForcing_eq_differential {θ : ℝ}
    (hlo : -Real.pi / 2 < θ) (hhi : θ < Real.pi / 2) :
    borelTrigForcing θ = ((Real.sin θ : ℂ) ^ 2 - 1) *
      deriv slitBorelH (Real.sin θ : ℂ) + (Real.sin θ : ℂ) * slitBorelH (Real.sin θ : ℂ) :=
  (slitBorelH_regularSingular_equation (sin_mem_borelSlit hlo hhi)).symm

/-- The actual ODE becomes an exact nonsingular angular derivative. -/
theorem borelTrigFlux_hasDerivAt {θ : ℝ}
    (hlo : -Real.pi / 2 < θ) (hhi : θ < Real.pi / 2) :
    HasDerivAt borelTrigFlux (-borelTrigForcing θ) θ := by
  have hd := (slitBorelH_analytic _ (sin_mem_borelSlit hlo hhi)).differentiableAt.hasDerivAt
  have hH := hd.comp_ofReal.scomp θ (Real.hasDerivAt_sin θ)
  have hC := (Real.hasDerivAt_cos θ).ofReal_comp
  have he := slitBorelH_regularSingular_equation (sin_mem_borelSlit hlo hhi)
  have hs : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  convert hC.mul hH using 1
  · rfl
  · dsimp only [borelTrigForcing]
    simp only [Function.comp_def, Complex.ofReal_neg, Complex.real_smul]
    linear_combination he - hs * deriv slitBorelH (Real.sin θ : ℂ)

lemma borelTrigForcing_continuousAt {θ : ℝ}
    (hlo : -Real.pi / 2 < θ) (hhi : θ < Real.pi / 2) : ContinuousAt borelTrigForcing θ := by
  have hp := slitBorelH_analytic _ (sin_mem_borelSlit hlo hhi)
  have hsin : ContinuousAt (fun u : ℝ => (Real.sin u : ℂ)) θ := by fun_prop
  have hH := hp.continuousAt.comp (f := fun u : ℝ => (Real.sin u : ℂ)) hsin
  have hD := hp.deriv.continuousAt.comp (f := fun u : ℝ => (Real.sin u : ℂ)) hsin
  have hc := ((hsin.pow 2).sub_const 1).mul hD |>.add (hsin.mul hH)
  change Tendsto borelTrigForcing (𝓝 θ) (𝓝 (borelTrigForcing θ))
  rw [borelTrigForcing_eq_differential hlo hhi]
  apply hc.congr'
  filter_upwards [isOpen_Ioo.mem_nhds (show θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2)
    from ⟨hlo, hhi⟩)] with u hu
  simpa only [Pi.pow_apply, Pi.mul_apply, Function.comp_def] using
    (borelTrigForcing_eq_differential hu.1 hu.2).symm

/-- Finite exact identity, from zero to every theta strictly before the
first Borel singularity; there is no singular endpoint integrability premise. -/
theorem borelTrigForcing_integral {b : ℝ} (hb : 0 ≤ b) (hbp : b < Real.pi / 2) :
    (∫ θ : ℝ in 0..b, borelTrigForcing θ) = -borelTrigFlux b := by
  have hcont : ContinuousOn borelTrigForcing (uIcc 0 b) := by
    rw [uIcc_of_le hb]
    intro θ hθ
    exact (borelTrigForcing_continuousAt (by linarith [hθ.1, Real.pi_pos])
      (hθ.2.trans_lt hbp)).continuousWithinAt
  have hderiv : ∀ θ ∈ uIcc 0 b, HasDerivAt borelTrigFlux (-borelTrigForcing θ) θ := by
    rw [uIcc_of_le hb]
    intro θ hθ
    exact borelTrigFlux_hasDerivAt (by linarith [hθ.1, Real.pi_pos]) (hθ.2.trans_lt hbp)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable.neg
  have hz : borelTrigFlux 0 = 0 := by simp [borelTrigFlux, slitBorelH_zero]
  rw [intervalIntegral.integral_neg, hz, sub_zero] at he
  exact neg_eq_iff_eq_neg.mp he

end WP.Analysis.PainleveConnectionValue
