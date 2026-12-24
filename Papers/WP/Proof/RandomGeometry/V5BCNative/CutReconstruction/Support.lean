import Papers.WP.Proof.RandomGeometry.V5BCNative.CutReconstruction.Source

/-! Strict native support and exact original coloured frame of each
reconstructed earliest-cut fibre. No target support is assumed as a field. -/
noncomputable section
namespace WP.V5.Brownian.BC.CutReconstruction
open Common RootCone SourceTail FixedCutProduct FirstHalfFactor MeasureTheory ProbabilityTheory Set
open WP.V5.Brownian.BC.Geometry ComponentPruning TerminalPort FirstCut
open scoped ENNReal ProbabilityTheory

lemma source_strict_valid_ae (θ : SpineType) (T : ClassicalSpineSource θ) :
    ∀ᵐ ω ∂sourceTrajectoryLaw θ T,ValidTrajectory θ.val ω := by
  unfold sourceTrajectoryLaw
  apply (ae_map_iff measurable_subtype_coe.aemeasurable
    (SourceConstruction.measurableSet_validTrajectory θ.val)).mpr
  exact ae_of_all _ (fun w => w.property)

/-- Each genuine product fibre reconstructs strict actual native data and
its earliest detector event, including both orientation and every side tree. -/
theorem fibre_join_strict_earliest (S : SourceFamily) (h : ℕ) (θ : SpineType)
    (T : ClassicalSpineSource θ) :
    ∀ᵐ q ∂fibreLaw S h θ,
      ValidTrajectory θ.val (join (h+1) q.1 q.2) ∧
      join (h+1) q.1 q.2∈earliestCutEvent h := by
  have hμ : ∀ᵐ ω ∂(sourceTrajectoryLaw θ T).restrict (earliestCutEvent h),
      ValidTrajectory θ.val ω ∧ ω∈earliestCutEvent h :=
    (ae_restrict_of_ae (source_strict_valid_ae θ T)).and
      (ae_restrict_mem (measurableSet_earliestCutEvent h))
  rw [←fibre_join_eq_source_restriction S h θ T] at hμ
  exact ae_of_ae_map (measurable_join (h+1)).aemeasurable hμ

/-- The true reconstructed source has the original fixed complete coloured
parent frame, uniform over replacement of the WHOLE nonobtuse child.
This is finite-context support; whole quotient-head range identification is
separate and is not manufactured by this theorem. -/
theorem fibre_actual_parent_frame (S : SourceFamily) (h : ℕ) (θ : SpineType)
    (T : ClassicalSpineSource θ) :
    ∀ᵐ q ∂fibreLaw S h θ,
      ValidTrajectory θ.val (join (h+1) q.1 q.2) ∧
      ∃ b : BlackContext,∀ U : AngleTree,incomingNonobtuse U →
        crop (graftPrefix (h+1) q.1 U)=b.fill U := by
  filter_upwards [fibre_join_strict_earliest S h θ T] with q hq
  refine ⟨hq.1,?_⟩
  have hn := hq.2.1
  rw [join_prefix] at hn
  have hc := hq.2.2.1
  change continuationType (join (h+1) q.1 q.2 h)≤Real.pi/2 at hc
  rw [join,dite_eq_left (by omega : h<h+1)] at hc
  exact first_cut_parent_factor h q.1 hc hn

end WP.V5.Brownian.BC.CutReconstruction
