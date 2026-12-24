import Papers.WP.Proof.Statements.Basic

/-! The explicit real kernel for the shifted log-Gamma Laplace identity.
Its value at zero uses Lean's totalized division. The integral identity and
the analytic removable extension are proved in separate modules. -/
noncomputable section
namespace WP.External

/- At zero the raw totalized quotient has value zero; only its Ioi integral is
used. The genuine analytic removable germ is constructed separately. -/
@[blueprint "ext:stirling"]
def gammaLogRatioKernel (a t : ℝ) : ℝ :=
  (a-(1-Real.exp (-a*t))/(1-Real.exp (-t)))/t

end WP.External
