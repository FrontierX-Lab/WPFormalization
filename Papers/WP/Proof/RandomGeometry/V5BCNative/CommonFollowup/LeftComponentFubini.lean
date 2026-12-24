import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.ComponentFubini

/-! The left-spine chart swaps both the stored left/right types and the
coordinate blocks, so output angles are always (finite, continuation). -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

def leftSpineSplit (s : Shape) (c : WP.V5.BC.PrefixContext Unit) :
    WP.V5.BC.Coordinates (.node () (c.plug .nil) s) ≃ᵐ
      (ℝ × ℝ) × WP.V5.BC.Coordinates s × WP.V5.BC.Coordinates (c.plug .nil) :=
  (WP.V5.BC.splitBranch (c.plug .nil) s).trans
    ((MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)).prodCongr
      (MeasurableEquiv.prodComm :
        (WP.V5.BC.Coordinates (c.plug .nil) × WP.V5.BC.Coordinates s) ≃ᵐ
          (WP.V5.BC.Coordinates s × WP.V5.BC.Coordinates (c.plug .nil))))

theorem measurePreserving_leftSpineSplit (s : Shape) (c : WP.V5.BC.PrefixContext Unit) :
    MeasurePreserving (leftSpineSplit s c) (WP.V5.BC.angleVolume (.node () (c.plug .nil) s))
      ((volume : Measure (ℝ × ℝ)).prod (branchBaseMeasure s c)) := by
  have hangle : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    change MeasurePreserving Prod.swap ((volume : Measure ℝ).prod volume)
      ((volume : Measure ℝ).prod volume)
    exact Measure.measurePreserving_swap
  have hcoords := Measure.measurePreserving_swap
    (μ := WP.V5.BC.angleVolume (c.plug .nil)) (ν := WP.V5.BC.angleVolume s)
  exact (hangle.prod hcoords).comp (WP.V5.BC.measurePreserving_splitBranch (c.plug .nil) s)

theorem rawSplit_leftInverse (s : Shape) (c : WP.V5.BC.PrefixContext Unit)
    (q : (ℝ × ℝ) × WP.V5.BC.Coordinates s × WP.V5.BC.Coordinates (c.plug .nil)) :
    WP.V5.BC.splitBranch (c.plug .nil) s ((leftSpineSplit s c).symm q) =
      ((q.1.2, q.1.1), q.2.2, q.2.1) := by
  change WP.V5.BC.splitBranch (c.plug .nil) s
    ((WP.V5.BC.splitBranch (c.plug .nil) s).symm ((q.1.2, q.1.1), q.2.2, q.2.1)) = _
  exact (WP.V5.BC.splitBranch (c.plug .nil) s).apply_symm_apply _

/-- The left component has the SAME finite/continuation generative law after
its literal left/right type ordering is respected. -/
theorem left_component_disintegration (θ : SpineType) (s : Shape)
    (c : WP.V5.BC.PrefixContext Unit) :
    (WP.V5.BC.infinitePrefixComponent θ.val (.left () s c)).map
      (leftSpineSplit s c) = branchIntegratedMeasure θ.val s c := by
  let f : WP.V5.BC.Coordinates (.node () (c.plug .nil) s) → ℝ≥0∞ :=
    fun x => WP.V5.BC.infinitePrefixDensity θ.val (.left () s c) x
  have hf : Measurable f := WP.V5.BC.measurable_infinitePrefixDensity θ.val (.left () s c)
  change ((WP.V5.BC.angleVolume (.node () (c.plug .nil) s)).withDensity f).map
    (leftSpineSplit s c) = _
  rw [map_withDensity_equiv (leftSpineSplit s c) _ _
    (measurePreserving_leftSpineSplit s c).map_eq f hf]
  rw [branchIntegrated_density]
  apply congrArg (fun f => ((volume : Measure (ℝ × ℝ)).prod
    (branchBaseMeasure s c)).withDensity f)
  funext q
  have hp := left_prefix_density θ s c ((leftSpineSplit s c).symm q)
  erw [rawSplit_leftInverse] at hp
  rw [branchDensity, sideDensity_mul]
  change f ((leftSpineSplit s c).symm q) = _
  simpa only [mul_assoc] using hp

end WP.V5.Brownian.BC.Common.Followup
