import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinarySpatialVariance
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualBlackKestenPhysicalDurations
import Mathlib.Probability.CentralLimitTheorem

/-! The actual physical labels between the successive half-type
regenerations obey the iid central limit theorem at the genuine cut clock. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common FixedCutProduct SourceConstruction RootCone WP.V5.Brownian.BC.Geometry

/-- The signed label increment between successive physical half cuts. -/
def originalBlackKestenPhysicalIncrement (ω : Trajectory) (j : ℕ) : ℝ :=
  actualBlackMutantPhysicalLabelIncrement (originalBlackKestenSpineAt j ω).1

theorem measurable_originalBlackKestenPhysicalIncrement :
    Measurable originalBlackKestenPhysicalIncrement :=
  measurable_pi_iff.mpr (fun n =>
    (measurable_actualBlackMutantPhysicalLabelIncrement.comp measurable_fst).comp
      (measurable_originalBlackKestenSpineAt n))

/-- These are the very same independent marks of the original infinite
Kesten decomposition, now retaining only their physical labels. -/
theorem originalBlackKestenPhysicalIncrement_product (T : ClassicalSpineSource halfType) :
    (sourceTrajectoryLaw halfType T).map originalBlackKestenPhysicalIncrement =
      Measure.infinitePi (fun _ : ℕ => blackMutantRootMeasure.map
        actualBlackMutantPhysicalLabelIncrement) := by
  let _ := originalBlackKestenRootAndSides_probability
  let F (d : OriginalBlackKestenDecoration) := actualBlackMutantPhysicalLabelIncrement d.1
  have hF : Measurable F := measurable_actualBlackMutantPhysicalLabelIncrement.comp measurable_fst
  let f (ds : ℕ → OriginalBlackKestenDecoration) (n : ℕ) := F (ds n)
  have hf : Measurable f := measurable_pi_iff.mpr (fun n => hF.comp (measurable_pi_apply n))
  change (sourceTrajectoryLaw halfType T).map (f ∘ originalBlackKestenSpineReadout) = _
  rw [← Measure.map_map hf measurable_originalBlackKestenSpineReadout,
    original_halfType_blackKesten_identification T]
  rw [Measure.infinitePi_map_pi (fun _ : ℕ => originalBlackKestenRootAndSides) (fun _ : ℕ => hF)]
  congr 1
  funext n
  change originalBlackKestenRootAndSides.map
    (actualBlackMutantPhysicalLabelIncrement ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_actualBlackMutantPhysicalLabelIncrement measurable_fst,
    originalBlackKestenRootAndSides_map_fst]

/-- The integer clock elapsed by the first actual black regeneration blocks. -/
def originalBlackKestenElapsed (n : ℕ) (ω : Trajectory) : ℕ :=
  originalBlackKestenPrefixPhysicalLength n (originalBlackKestenPrefixReadout n ω).1

/-- At this clock the physical logarithmic path has the sum of the
independent block labels. -/
theorem originalBlackKestenElapsed_label (n : ℕ) (ω : Trajectory) :
    trajectoryLabel ω (originalBlackKestenElapsed n ω) =
      ∑ j ∈ Finset.range n, originalBlackKestenPhysicalIncrement ω j := by
  have h := (originalBlackKestenPrefix_physical_length_and_label n ω).2
  unfold originalBlackKestenElapsed
  rw [← h]
  clear h
  induction n generalizing ω with
  | zero => simp [originalBlackKestenPrefixPhysicalLabel]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    let s := originalBlackKestenStep ω
    change actualBlackMutantPhysicalLabelIncrement s.1.1 +
        originalBlackKestenPrefixPhysicalLabel n (originalBlackKestenPrefixReadout n s.2).1 =
      (∑ j ∈ Finset.range n, originalBlackKestenPhysicalIncrement s.2 j) +
        actualBlackMutantPhysicalLabelIncrement s.1.1
    rw [ih,add_comm]

/-- The same integer clock is exactly the sum of its genuine physical
block durations. -/
theorem originalBlackKestenElapsed_eq_sum (n : ℕ) (ω : Trajectory) :
    (originalBlackKestenElapsed n ω : ℝ) =
      ∑ j ∈ Finset.range n, originalBlackKestenPhysicalDuration ω j := by
  induction n generalizing ω with
  | zero => simp [originalBlackKestenElapsed,originalBlackKestenPrefixPhysicalLength]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    let s := originalBlackKestenStep ω
    change ((actualBlackMutantPhysicalEdgeLength s.1.1 +
        originalBlackKestenElapsed n s.2 : ℕ) : ℝ) =
      (∑ j ∈ Finset.range n, originalBlackKestenPhysicalDuration s.2 j) +
        (actualBlackMutantPhysicalEdgeLength s.1.1 : ℝ)
    rw [Nat.cast_add,ih,add_comm]

theorem originalBlackKestenElapsed_strongLaw (T : ClassicalSpineSource halfType) :
    ∀ᵐ ω ∂sourceTrajectoryLaw halfType T,
      Tendsto (fun n : ℕ => (originalBlackKestenElapsed n ω : ℝ) / n)
        atTop (𝓝 actualBlackMutantPhysicalLengthMean) := by
  simpa only [originalBlackKestenElapsed_eq_sum] using
    originalBlackKestenPhysicalDuration_strongLaw T

local instance originalHalfSourceProbability (T : ClassicalSpineSource halfType) :
    IsProbabilityMeasure (sourceTrajectoryLaw halfType T) :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr T.isProbability

/-- The original signed path evaluated at its genuine cut clock,
normalized by the square root of the number of blocks, converges to the
centered Gaussian of the exact size-biased angular second moment. -/
theorem originalBlackKestenElapsed_label_centralLimit (T : ClassicalSpineSource halfType) :
    TendstoInDistribution
      (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * trajectoryLabel ω (originalBlackKestenElapsed n ω))
      atTop (id : ℝ → ℝ) (fun _ => sourceTrajectoryLaw halfType T)
      (gaussianReal 0 actualBlackKestenLabelSecondMoment.toNNReal) := by
  let μ := sourceTrajectoryLaw halfType T
  let ν := blackMutantRootMeasure
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr
      T.isProbability
  let _ : IsProbabilityMeasure ν := original_blackMutantRootMeasure_probability
  let Δ := actualBlackMutantPhysicalLabelIncrement
  let X (n : ℕ) (ω : Trajectory) := originalBlackKestenPhysicalIncrement ω n
  have hΔ : Measurable Δ := measurable_actualBlackMutantPhysicalLabelIncrement
  have hX (n : ℕ) : Measurable (X n) :=
    (measurable_pi_apply n).comp measurable_originalBlackKestenPhysicalIncrement
  have hMarg (n : ℕ) : μ.map (X n) = ν.map Δ := by
    change μ.map ((fun x : ℕ → ℝ => x n) ∘ originalBlackKestenPhysicalIncrement) = _
    rw [← Measure.map_map (measurable_pi_apply n) measurable_originalBlackKestenPhysicalIncrement,
      originalBlackKestenPhysicalIncrement_product,Measure.infinitePi_map_eval]
  have hIndep : iIndepFun X μ := by
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map hX).mpr
    simp_rw [hMarg]
    exact originalBlackKestenPhysicalIncrement_product T
  have hSame (n : ℕ) : IdentDistrib (X n) (X 0) μ μ :=
    ⟨(hX n).aemeasurable,(hX 0).aemeasurable,(hMarg n).trans (hMarg 0).symm⟩
  have hInt : Integrable (fun d => Δ d ^ 2) ν :=
    (lintegral_ofReal_ne_top_iff_integrable (hΔ.pow_const (2 : ℕ)).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _)).mp actualBlackKestenLabelSecondMoment_ne_top
  have hFun (n : ℕ) {F : ℝ → ℝ} (hF : Measurable F) :
      (∫ ω, F (X n ω) ∂μ) = ∫ d, F (Δ d) ∂ν := by
    rw [← integral_map (hX n).aemeasurable hF.aestronglyMeasurable, hMarg,
      integral_map hΔ.aemeasurable hF.aestronglyMeasurable]
  have hIntId : Integrable (fun x : ℝ => x ^ 2) (ν.map Δ) :=
    (integrable_map_measure (measurable_id.pow_const (2 : ℕ)).aestronglyMeasurable hΔ.aemeasurable).mpr
      hInt
  have hX0 : Integrable (fun ω => X 0 ω ^ 2) μ :=
    (integrable_map_measure (measurable_id.pow_const (2 : ℕ)).aestronglyMeasurable
      (hX 0).aemeasurable).mp ((hMarg 0).symm ▸ hIntId)
  have hMem : MemLp (X 0) 2 μ := (memLp_two_iff_integrable_sq (hX 0).aestronglyMeasurable).mpr hX0
  have hZero : ∫ ω, X 0 ω ∂μ = 0 := (hFun 0 measurable_id).trans actualBlackKestenLabel_mean_zero
  have hVar : Var[X 0; μ] = actualBlackKestenLabelSecondMoment.toReal := by
    rw [variance_eq_integral (hX 0).aemeasurable,hZero]
    simp only [sub_zero]
    have hSqM : Measurable (fun x : ℝ => x ^ 2) := measurable_id.pow_const (2 : ℕ)
    rw [hFun 0 hSqM,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
        (hΔ.pow_const (2 : ℕ)).aestronglyMeasurable]
    rfl
  have hLaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 Var[X 0; μ].toNNReal)
      (gaussianReal 0 actualBlackKestenLabelSecondMoment.toNNReal) := by
    have hNN : actualBlackKestenLabelSecondMoment.toReal.toNNReal =
        actualBlackKestenLabelSecondMoment.toNNReal := by
      apply Subtype.ext
      exact Real.coe_toNNReal _ ENNReal.toReal_nonneg
    rw [hVar,hNN]
    exact ⟨aemeasurable_id,Measure.map_id⟩
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub hLaw hMem hIndep hSame
  simpa only [hZero,mul_zero,sub_zero,originalBlackKestenElapsed_label] using h

end WP.V5.Brownian.BC.OrdinaryOffspring
