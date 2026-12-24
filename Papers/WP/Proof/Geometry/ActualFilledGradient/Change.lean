import Papers.WP.Proof.Geometry.ActualFilledCurvature.Atlas

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledGradient
open WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.CuspRadialEnergy Set Filter
open scoped _root_.Topology

/-- Actual complex cotangent chain rule in both real directions. -/
theorem complex_energy_comp (f g:ℂ→ℂ) (z:ℂ)
    (hf:DifferentiableAt ℝ f (g z)) (hg:DifferentiableAt ℂ g z) :
    euclideanEnergy (f ∘ g) z=‖deriv g z‖^2*euclideanEnergy f (g z) := by
  have hd := hf.hasFDerivAt.comp z (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  unfold euclideanEnergy
  rw [hd.fderiv]
  change ‖fderiv ℝ f (g z) (1*deriv g z)‖^2+
    ‖fderiv ℝ f (g z) (Complex.I*deriv g z)‖^2 = _
  rw [one_mul,mul_comm Complex.I,complex_cotangent_norm_rotation,Complex.normSq_eq_norm_sq]

/-- True coefficient cocycle and true point/function germ cancel the
SAME squared complex Jacobian in the Dirichlet density. -/
theorem weighted_energy_change (f F:ℂ→ℂ) (v w:ℂ→ℝ) (g:ℂ→ℂ) (z:ℂ)
    (hf:DifferentiableAt ℝ F (g z)) (hg:DifferentiableAt ℂ g z)
    (h0:deriv g z≠0) (hv:0<v (g z))
    (hw:w z=v (g z)*‖deriv g z‖^2) (hF:f=ᶠ[𝓝 z]F ∘ g) :
    euclideanEnergy f z/w z=euclideanEnergy F (g z)/v (g z) := by
  have hE : euclideanEnergy f z=euclideanEnergy (F ∘ g) z := by
    unfold euclideanEnergy
    rw [hF.fderiv_eq]
  rw [hE,complex_energy_comp F g z hf hg,hw]
  field_simp [hv.ne',pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)]
end WP.V5.Spectral.FilledGradient
