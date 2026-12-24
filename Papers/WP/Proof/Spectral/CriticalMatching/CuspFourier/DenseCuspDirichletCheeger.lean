import Papers.WP.Proof.External.Classical.CuspCoreDirichletCheeger

/-! The exact compact-core Dirichlet estimate in Appendix R, coupled to
the original zero-mean cusp truncation and its Friedrichs operator. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.DenseCuspZero

open Set MeasureTheory WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.AnchoredHull
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- Apply the classical Dirichlet inequality to the very same compact
core and positive Friedrichs operator used by the original cutoff.
The connected-domain infimum has the exact original normalization. -/
theorem original_cusp_zero_dirichlet_truncation
    (hClassical : CompactCoreDirichletCheegerInput) : ∃ c : ℝ, 0 < c ∧ ∀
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
        ENNReal.ofReal c * min 1 (hD ^ 2 / 4) ≤ eta C.atlas b := by
  obtain ⟨c, hc, hCut⟩ := original_eta_ge_spectral_dirichlet_bottom
  refine ⟨c, hc, ?_⟩
  intro G n C
  dsimp only
  let := C.discrete
  let := C.free
  intro hArea b hb hSmall hG
  let δ := circumferenceDepth (b / 2)
  let M := deepParabolicTruncation C.lift.group δ
  have hδ : 0 < δ := depth_pos (by positivity)
  have hQuarter : δ < 1 / 4 := by
    have hbExp : b ≤ b * Real.exp 1 := le_mul_of_one_le_right hb.le (Real.one_le_exp (by norm_num))
    apply Real.sinh_lt_sinh.mp
    change Real.sinh (Real.arsinh ((b / 2) / 2)) < _
    rw [Real.sinh_arsinh]
    linarith
  have hM : IsCompact M := isCompact_deepParabolicTruncation C.lift.group hArea δ hδ
  let hInjective := coreFormProjection_injective M hG
  let hDense := coreFormProjection_dense M hG
  have hD := hClassical C.lift.group hArea δ hδ hQuarter hG hInjective hDense
  have hη := hCut C hArea b hb hSmall hG
  change ENNReal.ofReal c * min 1 (ENNReal.ofReal
    (sInf (PartialSpectral.realSpectrum (originalCoreDirichletLaplacian M hG)))) ≤ eta C.atlas b at hη
  rw [← originalCoreDirichletLaplacianAtProjection_eq M hG hInjective hDense] at hη
  refine ⟨hInjective, hDense, original_core_dirichlet_cheeger_connected C.lift.group M hM,
    hD, hη, ?_⟩
  exact (mul_le_mul_of_nonneg_left (min_le_min_left _ hD) (show 0 ≤ ENNReal.ofReal c from zero_le)).trans hη

end WP.V5.Stage1.DenseCuspZero
