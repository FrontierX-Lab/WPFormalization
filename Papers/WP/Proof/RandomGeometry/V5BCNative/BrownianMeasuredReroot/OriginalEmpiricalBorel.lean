import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.FiniteReadout

/-! Borel empirical readout and measured rerooting on the original compact
Brownian coding. The finite multipointed distributional identity is the
only hypothesis beyond the given path law. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace WP.V5.Brownian.MeasuredReroot

open MeasureTheory WP.V5.MeasuredGeometry WP.V5.Brownian.TangentCoding
open scoped unitInterval ENNReal

/-- The exact sample measure, keeping the multiplicity of all marks. -/
theorem measurable_empirical_contour (n : ℕ) :
    Measurable (fun w : ℕ → I => empirical w n) := by
  let c := (((n + 1 : ℕ) : ℝ≥0∞))⁻¹
  let mass (w : ℕ → I) : Measure I := c • ∑ i ∈ Finset.range (n + 1), Measure.dirac (w i)
  have hMass : Measurable mass := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    have he : (fun w => mass w S) = fun w =>
        c * ∑ i ∈ Finset.range (n + 1), Measure.dirac (w i) S := by
      funext w
      rw [show mass w = c • ∑ i ∈ Finset.range (n + 1), Measure.dirac (w i) from rfl,
        Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
    rw [he]
    apply Measurable.const_mul
    apply Finset.measurable_fun_sum
    intro i _
    exact (Measure.measurable_coe hS).comp (Measure.measurable_dirac.comp (measurable_pi_apply i))
  exact hMass.subtype_mk

/-- The entire original metric space equipped with the empirical law on
its original marks is jointly Borel in the paths, root and marks. -/
theorem measurable_empiricalUnitSphereAt (n : ℕ) :
    Measurable (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
      empiricalUnitSphereAt w.1.1 w.1.2 w.2 n) := by
  let input (w : (LifetimeLabelPaths × I) × (ℕ → I)) :=
    ((w.1.1,w.1.2), empirical w.2 n)
  have hInput : Measurable input :=
    (measurable_fst.fst.prodMk measurable_fst.snd).prodMk
      ((measurable_empirical_contour n).comp measurable_snd)
  let read (p : (LifetimeLabelPaths × I) × ProbabilityMeasure I) :=
    toCompactGHP (contourProbabilityCarrier p.1 p.2)
  have h : Measurable (read ∘ input) :=
    Measurable.comp (show Measurable read from measurable_contourProbabilityCarrier) hInput
  have he : (read ∘ input) = (fun w => empiricalUnitSphereAt w.1.1 w.1.2 w.2 n) := by
    funext w
    rfl
  exact he ▸ h

/-- The original natural-area Brownian sphere is invariant under an
independent area root, given the classical finite multipointed identities. -/
theorem measured_brownian_reroot_of_original_finite_mark_laws
    (μ : Measure LifetimeLabelPaths) [IsProbabilityMeasure μ] :
    let P := (μ.prod (volume : Measure I)).prod contourMarkLaw
    (∀ n, P.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
      empiricalUnitSphereAt w.1.1 0 w.2 n) =
        P.map (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
          empiricalUnitSphereAt w.1.1 w.1.2 w.2 n)) →
    μ.map (fun w => measuredUnitSphereAt w 0) =
      (μ.prod (volume : Measure I)).map (fun w : LifetimeLabelPaths × I => measuredUnitSphereAt w.1 w.2) := by
  intro P hMarks
  have hBase : Measurable (fun w : LifetimeLabelPaths × I => measuredUnitSphereAt w.1 w.2) :=
    measurable_measuredUnitSphereAt
  let addRoot (p : LifetimeLabelPaths) : LifetimeLabelPaths × I := (p,0)
  have hAddRoot : Measurable addRoot := measurable_id.prodMk measurable_const
  have hCompRoot : Measurable ((fun w : LifetimeLabelPaths × I => measuredUnitSphereAt w.1 w.2) ∘ addRoot) :=
    hBase.comp hAddRoot
  have hRoot : Measurable (fun w : LifetimeLabelPaths => measuredUnitSphereAt w 0) := hCompRoot
  let reset (w : (LifetimeLabelPaths × I) × (ℕ → I)) : (LifetimeLabelPaths × I) × (ℕ → I) :=
    ((w.1.1,0),w.2)
  have hReset : Measurable reset :=
    (measurable_fst.fst.prodMk measurable_const).prodMk measurable_snd
  have hA (n : ℕ) : AEMeasurable (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
      empiricalUnitSphereAt w.1.1 0 w.2 n) P := by
    have h := (measurable_empiricalUnitSphereAt n).comp hReset
    exact h.aemeasurable
  have hB (n : ℕ) : AEMeasurable (fun w : (LifetimeLabelPaths × I) × (ℕ → I) =>
      empiricalUnitSphereAt w.1.1 w.1.2 w.2 n) P :=
    (measurable_empiricalUnitSphereAt n).aemeasurable
  exact measured_brownian_reroot_of_multipointed_laws μ hRoot hBase hA hB hMarks

end WP.V5.Brownian.MeasuredReroot
