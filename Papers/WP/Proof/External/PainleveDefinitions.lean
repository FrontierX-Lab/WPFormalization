import Papers.WP.Proof.HigherOrder.EndpointFormal

/-! The original fixed Painlevé action, Stokes amplitude and normalized actual
coefficient sequence. No existence or asymptotic theorem is imported. -/
noncomputable section
namespace WP.External

@[blueprint "ext:painleve-leading"]
def painleveAction : ℝ := 8*Real.sqrt 3/5

@[blueprint "ext:painleve-leading"]
def stokesAmplitude : ℝ := Real.rpow 3 (1/4 : ℝ)/(2*Real.sqrt Real.pi)

@[blueprint "ext:painleve-leading"]
def normalizedZeroInstanton (g : ℕ) : ℝ :=
  -Real.pi/stokesAmplitude * Real.rpow painleveAction (2*(g : ℝ)-1/2) *
    (HigherOrder.zeroInstantonCoefficient g : ℝ) / Real.Gamma (2*(g : ℝ)-1/2)


end WP.External
