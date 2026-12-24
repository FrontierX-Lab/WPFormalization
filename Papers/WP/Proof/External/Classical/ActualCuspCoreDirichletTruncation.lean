import Papers.WP.Proof.External.Classical.ActualCuspCoreDirichletCheeger
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspDirichletCheeger

/-! The original cusp-zero truncation bound with its Dirichlet input supplied. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.DenseCuspZero

open Set MeasureTheory WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.AnchoredHull
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- Same quotient, cusp data, threshold range, connected-domain infimum,
and spectral bottom as in the original truncation theorem. -/
theorem original_cusp_zero_dirichlet_truncation_actual
    : ∃ c : ℝ, 0 < c ∧ ∀
    {G : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry G n),
    let _ : DiscreteTopology C.lift.group := C.discrete
    let _ : IsCancelSMul C.lift.group ℍ := C.free
    OrbitSurface.area C.lift.group univ ≠ ⊤ → ∀ b : ℝ, 0 < b →
      b * Real.exp 1 < 2 * Real.sinh (1 / 4) →
    ∀ _hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group),
    let M := deepParabolicTruncation C.lift.group (circumferenceDepth (b / 2))
    ∃ (hInjective : Function.Injective (coreFormProjection M))
      (hDense : DenseRange (coreFormProjection M)),
      let spectralBottom := ENNReal.ofReal
        (sInf (PartialSpectral.realSpectrum
          (originalCoreDirichletLaplacianAtProjection M hInjective hDense)))
      let hD := originalCoreDirichletCheeger C.lift.group M
      let hConnected := ⨅ (D : Set (OrbitSurface C.lift.group))
        (_ : (IsOpen D ∧ D.Nonempty ∧ closure D ⊆ interior M ∧
          HasNativeSmoothBoundary C.lift.group D) ∧ IsConnected D),
        (Measure.hausdorffMeasure 1) (frontier D) / OrbitSurface.area C.lift.group D
      hD = hConnected ∧ hD ^ 2 / 4 ≤ spectralBottom ∧
        ENNReal.ofReal c * min 1 spectralBottom ≤ eta C.atlas b ∧
        ENNReal.ofReal c * min 1 (hD ^ 2 / 4) ≤ eta C.atlas b :=
  original_cusp_zero_dirichlet_truncation compactCoreDirichletCheeger_actual

end WP.V5.Stage1.DenseCuspZero
