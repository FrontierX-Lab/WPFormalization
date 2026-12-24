import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.FiniteProbabilityReadout

noncomputable section
set_option autoImplicit false
open Set MeasureTheory WP.V5.MeasuredGeometry
open scoped unitInterval

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.TangentCoding

/-- The original duration-one rooted measured code is jointly Borel in
both original continuous paths and its original root time. -/
theorem measurable_measuredUnitSphereAt :
    Measurable (fun p : LifetimeLabelPaths × I => measuredUnitSphereAt p.1 p.2) := by
  let mark (p : LifetimeLabelPaths × I) : (LifetimeLabelPaths × I) × ProbabilityMeasure I :=
    ((p.1,p.2),unitTimeProbability)
  let read (p : (LifetimeLabelPaths × I) × ProbabilityMeasure I) :=
    toCompactGHP (contourProbabilityCarrier p.1 p.2)
  have hMark : Measurable mark :=
    (measurable_fst.prodMk measurable_snd).prodMk measurable_const
  have h : Measurable (read ∘ mark) :=
    Measurable.comp (show Measurable read from measurable_contourProbabilityCarrier) hMark
  have he : (read ∘ mark) = (fun p => measuredUnitSphereAt p.1 p.2) := by
    funext p
    rfl
  exact he ▸ h

end WP.V5.Brownian.MeasuredReroot
