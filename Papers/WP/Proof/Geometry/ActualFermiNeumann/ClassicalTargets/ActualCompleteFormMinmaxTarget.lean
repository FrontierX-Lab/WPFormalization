import Papers.WP.Proof.Spectral.ActualDualEnergy

/-! UNINHABITED ordinary form-minmax target for the SAME complete actual
closed operator. The earlier approved Neumann target fixed a different typed
Hilbert carrier. No identification between those carriers is assumed here.
No trial, whole-kernel classification, gap, star or random conclusion is supplied. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral

/-- Full-kernel-perpendicular, inclusive positive counting below a genuine
essential threshold, for the literal double-supremum form with coefficient 2.
This is only a proposition and has NO inhabitant in this proposal. -/
def ActualCompleteFormMinmaxTarget
    (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (hG : GraphSingleValued (closedDifferentialGraph Gamma)) : Prop :=
  IsSelfAdjoint (laplacian Gamma hG) →
  (∀ v : (laplacian Gamma hG).domain,
    0 ≤ (inner ℂ (v : ActualPDE.L2Space Gamma) (laplacian Gamma hG v)).re) →
  ∀ tau : ℝ, 0 < tau → essentialRealSpectrum (laplacian Gamma hG) ∩ Iio tau = ∅ →
  ∀ V : Submodule ℂ (ActualPDE.L2Space Gamma), FiniteDimensional ℂ V →
    V ≤ ((laplacian Gamma hG).ker)ᗮ →
  ∀ t : ℝ, 0 < t → t < tau →
    (∀ u ∈ V, WP.V5.DenseSpectral.ActualDualEnergy.energy Gamma hG u ≤
      ENNReal.ofReal (t * ‖u‖ ^ 2)) →
    (Module.finrank ℂ V : ℝ≥0∞) ≤ pointSpectralMeasure (laplacian Gamma hG) (Ioc 0 t)

end WP.V5.Stage1.FermiCollar.ClassicalTargets
