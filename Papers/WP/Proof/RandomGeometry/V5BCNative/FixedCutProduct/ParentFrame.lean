import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedCutProduct.CutSum

/-! Actual support of the stopped-prefix marginal and its already-proved
literal coloured-crop factor. This does not assume a head/forest law. -/
noncomputable section
namespace WP.V5.Brownian.BC.FixedCutProduct
open Common Common.Followup RootCone SourceTail FirstHalfFactor MeasureTheory ProbabilityTheory Set
open WP.V5.Brownian.BC.Geometry ComponentPruning TerminalPort FirstCut
open scoped ENNReal ProbabilityTheory

lemma earliestPrefix_support (h : ℕ) (θ : SpineType) :
    ∀ᵐ p ∂earliestPrefixMeasure h θ,
      NoEarlierCut h p ∧ continuationType (p (Fin.last h))≤Real.pi/2 := by
  have hc : ∀ᵐ p ∂cutPrefixMeasure h θ halfType,
      continuationType (p (Fin.last h))≤Real.pi/2 := by
    unfold cutPrefixMeasure
    apply (ae_withDensity_iff (measurable_terminalConeWeight h halfType)).mpr
    apply ae_of_all
    intro p hp
    by_contra hn
    apply hp
    exact ite_eq_right hn
  filter_upwards [ae_restrict_mem (measurableSet_earlierFree h),ae_restrict_of_ae hc] with p hp hpc
  exact ⟨hp,hpc⟩

/-- Almost every recorded parent prefix has a fixed complete coloured frame,
uniform for every replacement of the WHOLE incoming-nonobtuse child. -/
theorem earliestPrefix_actual_parent_frame (h : ℕ) (θ : SpineType) :
    ∀ᵐ p ∂earliestPrefixMeasure h θ,∃ b : BlackContext,
      ∀ U : AngleTree,incomingNonobtuse U →
        crop (graftPrefix (h+1) p U)=b.fill U := by
  filter_upwards [earliestPrefix_support h θ] with p hp
  exact first_cut_parent_factor h p hp.2 hp.1

end WP.V5.Brownian.BC.FixedCutProduct
