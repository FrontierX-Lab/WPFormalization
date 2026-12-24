import Papers.WP.Proof.Spectral.V5ActualLaplacian
import Papers.WP.Proof.Spectral.Hecke.Poincare.SurfaceSeriesComparison
import Papers.WP.Proof.Spectral.PattersonSullivan.SpectralLower
import Papers.WP.Proof.Spectral.PattersonSullivan.ActualPositiveQuotientResolvent

/-! Patterson–Sullivan's spectral comparison on the original complete
quotient follows from the orbital supersolution and below-bottom resolvent
bounds on the same differential graph. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.Classical
open WP.V5.Local WP.V5.Local.Representation WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups

/-- The original Patterson–Sullivan formula, with the quarter threshold and
without a finite-area hypothesis. -/
theorem patterson_sullivan_spectral_bottom :
  ∀ (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
    (hd : DiscreteTopology l.group) (hf : IsCancelSMul l.group ℍ),
    letI := hd
    letI := hf
    ∀ hGraph : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group),
      sInf (PartialSpectral.realSpectrum (ActualOperator.laplacian l.group hGraph))=
        if surfaceCriticalExponent Gamma ≤ 1/2 then (1/4 : ℝ)
        else surfaceCriticalExponent Gamma*(1-surfaceCriticalExponent Gamma) := by
  intro Gamma l hd hf
  letI := hd
  letI := hf
  intro hGraph
  exact le_antisymm
    (PattersonSullivan.actual_spectralBottom_le_original_branch_of_resolvent Gamma l hGraph
      (PattersonSullivan.actual_positiveQuotientResolventSolvable l.group hGraph))
    (PattersonSullivan.patterson_sullivan_lower_bound Gamma l hGraph)

end WP.V5.Spectral.Classical
