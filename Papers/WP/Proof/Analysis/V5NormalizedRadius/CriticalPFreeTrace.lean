import Papers.WP.Proof.Volumes.CriticalModelGrowth
import Papers.WP.Proof.Intersection.KdV.GenusKdV.NumericalTheory

/-! A P-free conclusion obtained by instantiating the already constructed
numerical theory. Every returned function is literally the same universal X,
Psi, inverseY and the same supplied actual critical coordinate data. -/
noncomputable section
namespace WP.V5.Stage1.NormalizedRadius
open WP WP.Analysis Set Filter
open scoped Topology

lemma critical_real_tilt_parameters (d:CriticalGaussianCoordinateData):
    ∃R:ℝ,0<R ∧ R<y₀ ∧ ∀δ∈Ioo (0:ℝ) R,∀h:ℝ,0<h→∀w:ℝ,|w|<R*Real.sqrt h→
      let u:ℂ:=-Complex.I*(w:ℂ)/(Real.sqrt h:ℂ)
      let x:ℝ:=XR (y₀-δ)*Real.exp (w/Real.sqrt (h*euler Psi (XR (y₀-δ))))
      let ε:ℝ:=y₀-inverseY x
      x∈Ioo (0:ℝ) xCritical ∧ δ/2≤ε ∧ ε≤2*δ ∧
        (δ:ℂ)*d.q ((δ:ℂ),u)=(ε:ℂ):= by
  exact d.real_tilt_parameters WP.Analysis.DifferentialPolynomials.topologicalPsiTheory

end WP.V5.Stage1.NormalizedRadius

#print axioms WP.V5.Stage1.NormalizedRadius.critical_real_tilt_parameters
#print axioms WP.Analysis.DifferentialPolynomials.topologicalPsiTheory
