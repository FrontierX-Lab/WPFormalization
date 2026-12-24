module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

open MeasureTheory

noncomputable section

namespace DiskTranslationIntegral

/-- Translation of a genuine complex Lebesgue integral over a closed disk.
No continuity, integrability, or restriction on the radius is required. -/
theorem integral_closedBall_eq_translate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) (c : ℂ) (R : ℝ) :
    (∫ z in Metric.closedBall c R, f z) =
      ∫ z in Metric.closedBall (0 : ℂ) R, f (c + z) := by
  simpa using
    ((measurePreserving_add_left (volume : Measure ℂ) c).setIntegral_preimage_emb
      (Homeomorph.addLeft c).measurableEmbedding f (Metric.closedBall c R)).symm

end DiskTranslationIntegral
