import Papers.WP.Proof.Spectral.FixedEnergy.MovingResidualRadius

/-! The source regime H_g→∞ stated directly for the existing K.4 radius. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.LiteralCutTransplant

open Filter Real WP.V5.Stage1.CriticalMovingNumerics
open scoped Topology

/-- The actual model radius at the integer WP genus. -/
abbrev edgeResidualRadius (g : ℕ) (c : ℝ) : ℝ :=
  residualObservationRadius g c

private theorem source_residual_reciprocal_regime (c : ℕ→ℝ)
    (hRegime : Tendsto (fun g=>c g*Real.log g/Real.log (c g)⁻¹) atTop atTop) :
    Tendsto (fun g=>Real.log (1/c g)/(c g*Real.log g)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, inv_div, one_div] using tendsto_inv_atTop_zero.comp hRegime

/-- The original K.4 radius is sublogarithmic and its decay time diverges
faster than log(1/c). -/
theorem edge_residual_radius_limits (c : ℕ→ℝ)
    (hc : Tendsto c atTop (𝓝 0)) (hpos : ∀ᶠ g in atTop,0 < c g)
    (hRegime : Tendsto (fun g=>c g*Real.log g/Real.log (c g)⁻¹) atTop atTop) :
    Tendsto (fun g=>edgeResidualRadius g (c g)/Real.log g) atTop (𝓝 0) ∧
      Tendsto (fun g=>c g*edgeResidualRadius g (c g)/Real.log (c g)⁻¹) atTop atTop := by
  simpa only [edgeResidualRadius, one_div] using
    residual_observation_radius_scales (fun g : ℕ => (g:ℝ)) c
      tendsto_natCast_atTop_atTop hc hpos (source_residual_reciprocal_regime c hRegime)

/-- The literal K.4 cutoff beats every fixed power after renormalization. -/
theorem edge_residual_cutoff_superpolynomial (c : ℕ→ℝ)
    (hc : Tendsto c atTop (𝓝 0)) (hpos : ∀ᶠ g in atTop,0 < c g)
    (hRegime : Tendsto (fun g=>c g*Real.log g/Real.log (c g)⁻¹) atTop atTop)
    (A p : ℝ) (hA : 0 < A) :
    Tendsto (fun g=>(c g)^(-p)*Real.exp (-A*c g*edgeResidualRadius g (c g))) atTop (𝓝 0) := by
  apply (residual_observation_cutoff_little_o (fun g : ℕ => (g:ℝ)) c
    tendsto_natCast_atTop_atTop hc hpos (source_residual_reciprocal_regime c hRegime) A p hA).congr'
  filter_upwards [hpos] with g hg
  change Real.exp (-A*(c g*edgeResidualRadius g (c g)))/(c g)^p=
    (c g)^(-p)*Real.exp (-A*c g*edgeResidualRadius g (c g))
  rw [Real.rpow_neg hg.le,div_eq_mul_inv,mul_comm]
  congr 2
  ring

end WP.V5.Stage1.LiteralCutTransplant
