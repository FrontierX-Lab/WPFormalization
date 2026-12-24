import Papers.WP.Proof.Analysis.Painleve.GIKM.BorelTrigFlux

/-! The actual normalized connection coefficient is identified with a
convergent improper angular forcing trace. The trace is not assigned a
numerical value or assumed to be a connection constant. -/
noncomputable section
namespace WP.Analysis.PainleveConnectionValue
open Complex Set Filter MeasureTheory PainleveBorel PainleveCCHActual
open scoped Topology

lemma sin_lt_one_before {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) : Real.sin θ < 1 := by
  have hc := Real.cos_pos_of_mem_Ioo (show θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
    from ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
  nlinarith [Real.sin_sq_add_cos_sq θ]

lemma sin_tendsto_left_one :
    Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝[<] (1 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa only [Real.sin_pi_div_two] using
      (Real.continuous_sin.continuousAt (x := Real.pi / 2)).tendsto.mono_left
        nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 2 by positivity)] with θ hθ
    exact sin_lt_one_before hθ

lemma cos_sqrt_factors {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    Real.cos θ = Real.sqrt (1 + Real.sin θ) * Real.sqrt (1 - Real.sin θ) := by
  have hc := Real.cos_pos_of_mem_Ioo (show θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
    from ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  rw [← Real.sqrt_mul (by linarith : 0 ≤ 1 + Real.sin θ),
    show (1 + Real.sin θ) * (1 - Real.sin θ) = Real.cos θ ^ 2 by
      nlinarith [Real.sin_sq_add_cos_sq θ], Real.sqrt_sq_eq_abs, abs_of_pos hc]

/-- This is the actual connection coefficient, not a separately chosen
limit witness; the positive real radical and normalization are retained. -/
theorem borelTrigFlux_limit :
    Tendsto borelTrigFlux (𝓝[<] (Real.pi / 2)) (𝓝 ((Real.sqrt 2 : ℂ) * actualCCHLocalS)) := by
  have hH := actualCCHLocalS_limit.comp sin_tendsto_left_one
  have hroot : Tendsto (fun θ : ℝ => (Real.sqrt (1 + Real.sin θ) : ℂ))
      (𝓝[<] (Real.pi / 2)) (𝓝 (Real.sqrt 2 : ℂ)) := by
    have hc : Continuous (fun θ : ℝ => (Real.sqrt (1 + Real.sin θ) : ℂ)) := by fun_prop
    simpa only [Real.sin_pi_div_two, show (1 : ℝ) + 1 = 2 by norm_num] using
      (hc.continuousAt (x := Real.pi / 2)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim := hroot.mul hH
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 2 by positivity)] with θ hθ
  simp only [Function.comp_def]
  rw [borelTrigFlux, cos_sqrt_factors hθ, Complex.ofReal_mul]
  ring

def borelForcingTrace (b : ℝ) : ℂ := ∫ θ : ℝ in 0..b, borelTrigForcing θ

/-- Unconditional convergence and exact value of the true nonlinear forcing
trace. There is no endpoint integrability or numeric Stokes premise. -/
theorem borelForcingTrace_limit :
    Tendsto borelForcingTrace (𝓝[<] (Real.pi / 2))
      (𝓝 (-((Real.sqrt 2 : ℂ) * actualCCHLocalS))) := by
  apply borelTrigFlux_limit.neg.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 2 by positivity)] with b hb
  exact (borelTrigForcing_integral hb.1.le hb.2).symm

end WP.Analysis.PainleveConnectionValue
