import Papers.WP.Proof.Local.TupleIntegral.WindowTests

/-! The actual expected factorial measure gives no mass outside K_R^j. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Classical
namespace WP.V5.Local.TupleIntegral
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial
open WP.V5.Local.Factorial.InversionProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.External WP.External.HyperbolicPacking

theorem orderedFactorialMeasure_frame_window (Gamma : SurfaceGroup) (R : ℝ)
    (fr : FrameBundle Gamma) (j : ℕ) :
    orderedFactorialMeasure (frameConfiguration Gamma R fr) j (tupleWindow R j)ᶜ = 0 := by
  classical
  rw [orderedFactorialMeasure, Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro t _
  rw [Measure.dirac_apply' _ (measurableSet_tupleWindow R j).compl]
  apply Set.indicator_of_notMem
  exact fun ha => ha (fun i => mem_frameConfiguration_window Gamma R fr _ (t.val i).property)

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} Ppsi}
  {H : HyperbolicCurveGeometry.{0,v,w} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

theorem prelimitFactorialMeasure_window_compl_eq_zero (B : SourceBundle A hcomplete)
    (S : PrimitiveSamplingMeasurability B) (g n : ℕ) (hs : WP.Stable g n)
    (R : ℝ) (j : ℕ) : prelimitFactorialMeasure B g n hs R j (tupleWindow R j)ᶜ = 0 := by
  have he : Measurable (fun q : Configuration PSL2 =>
      orderedFactorialMeasure q j (tupleWindow R j)ᶜ) :=
    (Measure.measurable_coe (measurableSet_tupleWindow R j).compl).comp
      (ExpectedProof.measurable_orderedFactorialMeasure j)
  rw [prelimitFactorialMeasure, expectedFactorialMeasure,
    Measure.bind_apply (measurableSet_tupleWindow R j).compl
      (ExpectedProof.measurable_orderedFactorialMeasure j).aemeasurable,
    wpConfigurationLaw,
    Measure.lintegral_bind (S.family g n hs R).aemeasurable he.aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply ae_of_all
  intro X
  change (∫⁻ q : Configuration PSL2, orderedFactorialMeasure q j (tupleWindow R j)ᶜ
    ∂surfaceConfigurationLaw (B.cofiniteGroup g n hs X) R) = 0
  rw [surfaceConfigurationLaw,
    lintegral_map' he.aemeasurable (S.frame (B.cofiniteGroup g n hs X).val R).aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  exact ae_of_all _ fun fr => orderedFactorialMeasure_frame_window _ R fr j

end WP.V5.Local.TupleIntegral
