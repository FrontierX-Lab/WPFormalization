import Papers.WP.Proof.Local.HyperbolicLawReconstruction.Truncation
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped Topology NNReal BoundedContinuousFunction
namespace WP.V5.Local.HyperbolicLaw
open WP.V5.Local.Statements WP.V5.MeasuredGeometry
open WP.V5.MeasuredGeometry.CompactProper

/-- The ORIGINAL induced sigma suffices: ambient pushforward determines a
measure on this subtype, without claiming its range is an ambient Borel set. -/
theorem subtype_pushforward_injective (C : QuotientClassicalGeometry)
    (μ ν : Measure (HyperbolicClass C))
    (h : μ.map (fun x => x.val)=ν.map (fun x => x.val)) : μ=ν := by
  apply Measure.ext
  intro s hs
  change MeasurableSet[MeasurableSpace.comap (fun x : HyperbolicClass C => x.val)
    (inferInstance : MeasurableSpace ProperGHP)] s at hs
  obtain ⟨t,ht,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  have hm : Measurable (fun x : HyperbolicClass C => x.val) := measurable_subtype_coe
  simpa only [Measure.map_apply hm ht] using congrArg (fun m : Measure ProperGHP => m t) h

/-- Equal integer-ball marginals give equal integrals of every bounded
continuous test of the FULL original proper measured space. -/
theorem integral_eq_of_integer_ball_laws (C : QuotientClassicalGeometry)
    (μ ν : Measure (HyperbolicClass C)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ N : ℕ, ballLaw C μ (N : ℝ≥0)=ballLaw C ν (N : ℝ≥0))
    (f : ProperGHP →ᵇ ℝ) :
    (∫ x, f x.val ∂μ)=(∫ x, f x.val ∂ν) := by
  have hseq : ∀ N : ℕ, (∫ x, f (integerTruncation C N x) ∂μ)=
      ∫ x, f (integerTruncation C N x) ∂ν := by
    intro N
    have hf : StronglyMeasurable (fun b : CompactGHP => f (compactToProperClass b)) :=
      (f.continuous.comp CompactGlobal.continuous_compactToProperClass).measurable.stronglyMeasurable
    calc
      _ = ∫ b, f (compactToProperClass b) ∂ballLaw C μ (N : ℝ≥0) :=
        (integral_map_of_stronglyMeasurable (measurable_hyperbolicBall C N) hf).symm
      _ = ∫ b, f (compactToProperClass b) ∂ballLaw C ν (N : ℝ≥0) :=
        congrArg (fun m : Measure CompactGHP => ∫ b, f (compactToProperClass b) ∂m) (h N)
      _ = _ := integral_map_of_stronglyMeasurable (measurable_hyperbolicBall C N) hf
  exact tendsto_nhds_unique (integral_integerTruncation_tendsto C μ f)
    ((integral_integerTruncation_tendsto C ν f).congr' (Eventually.of_forall (fun N => (hseq N).symm)))

/-- Integer-ball laws determine ANY finite law on the actual unframed
hyperbolic-class subtype. No framed selector, full support, finite area,
length hypothesis, ProperGHP Polish claim or range-Borel premise occurs. -/
theorem finite_law_eq_of_integer_ball_laws (C : QuotientClassicalGeometry)
    (μ ν : Measure (HyperbolicClass C)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ N : ℕ, ballLaw C μ (N : ℝ≥0)=ballLaw C ν (N : ℝ≥0)) : μ=ν := by
  let _ : MetricSpace ProperGHP := CompactGlobal.properClassMetric
  apply subtype_pushforward_injective C μ ν
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hm : Measurable (fun x : HyperbolicClass C => x.val) := measurable_subtype_coe
  rw [integral_map_of_stronglyMeasurable hm f.continuous.measurable.stronglyMeasurable,
    integral_map_of_stronglyMeasurable hm f.continuous.measurable.stronglyMeasurable]
  exact integral_eq_of_integer_ball_laws C μ ν h f

end WP.V5.Local.HyperbolicLaw
