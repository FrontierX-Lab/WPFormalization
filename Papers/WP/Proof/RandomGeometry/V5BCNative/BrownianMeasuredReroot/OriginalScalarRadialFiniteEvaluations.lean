import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalScalarRadialInfiniteSampleLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformClockRankApproximation
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Exact finite-dimensional laws of the original continuous scalar bridge at its real
minimum and of the genuine normalized radial excursion. -/

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory WP.V5.Brownian.TangentCoding
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace WP.V5.Brownian.MeasuredReroot

open WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Time := Icc (0 : ℝ) 1
private abbrev ScalarPath := C(Time, ℝ)
private abbrev RadialPath := C(ℝ, ℝ)
private abbrev Clock := ℕ → ℝ
private abbrev Circle := AddCircle (1 : ℝ)

/-- Root the actual original scalar bridge at its chosen true circular minimum. -/
def originalMinimumRootedScalarUnitPath (e : ScalarPath) : ScalarPath :=
  actualArityBridgeCircularRotation e (actualArityBridgeCircularMinimum e)

theorem measurable_originalMinimumRootedScalarUnitPath :
    Measurable originalMinimumRootedScalarUnitPath :=
  continuous_actualArityBridgeCircularRotation.measurable.comp
    (measurable_id.prodMk measurable_actualArityBridgeCircularMinimum)

private theorem boundedNNRealGridTest_bound {J : Type*}
    (f : (J → ℝ) →ᵇ ℝ≥0) : ∃ c : ℝ≥0, ∀ x, f x ≤ c := by
  let z := BoundedContinuousFunction.const (J → ℝ) (0 : ℝ≥0)
  have hd (u : ℝ≥0) : nndist u 0 = u := by
    apply NNReal.eq
    change dist (u : ℝ) 0 = (u : ℝ)
    rw [dist_zero_right, Real.norm_eq_abs]
    exact abs_of_nonneg u.prop
  refine ⟨nndist f z, fun x => ?_⟩
  have h := BoundedContinuousFunction.nndist_coe_le_nndist (f := f) (g := z) x
  simpa only [z, BoundedContinuousFunction.const_apply, hd] using h

set_option maxHeartbeats 1100000 in
-- The finite sample dimension varies inside both sequences, while the tested dimension is fixed.
/-- The original continuously minimum-rooted scalar law and the original normalized
radial law have identical observations at every finite set of physical clock times. -/
theorem originalScalarRadial_finiteEvaluations_lintegral {J : Type*} [Finite J]
    (t : J → Time) (f : (J → ℝ) →ᵇ ℝ≥0) :
    (∫⁻ e, (f (fun j => originalMinimumRootedScalarUnitPath e (t j)) : ℝ≥0∞)
      ∂originalUnitScalarPathLaw) =
    ∫⁻ e, (f (fun j => e ((t j : Time).val)) : ℝ≥0∞)
      ∂normalizedExcursionRadialBridgeLaw.toMeasure := by
  let μ := originalUnitScalarPathLaw
  let ν := normalizedExcursionRadialBridgeLaw.toMeasure
  let clockLaw := originalUniformClockSequence
  let _ : IsProbabilityMeasure μ := isProbability_originalUnitScalarPathLaw
  let _ : IsProbabilityMeasure ν := inferInstance
  let _ : IsProbabilityMeasure clockLaw := inferInstance
  let a (e : ScalarPath) := originalScalarUnitMinimumTime e
  let r (n : ℕ) (j : J) := originalUniformClockApproxRank n (t j).val
  let S (n : ℕ) (p : Clock × ScalarPath) (j : J) :=
    observeOriginalRootedScalarHeights n (p.2,
      sortedOriginalUniformTimes n (prefixOriginalUniformClock n p.1)) (r n j)
  let R (n : ℕ) (p : Clock × RadialPath) (j : J) :=
    p.2 (sortedOriginalUniformTimes (n + 1)
      (prefixOriginalUniformClock (n + 1) p.1) (r n j))
  let S₀ (e : ScalarPath) (j : J) := originalMinimumRootedScalarUnitPath e (t j)
  let R₀ (e : RadialPath) (j : J) := e (t j).val
  let G (v : J → ℝ) := (f v : ℝ≥0∞)
  have hG : Measurable G := (ENNReal.continuous_coe.comp f.continuous).measurable
  have hObs (n : ℕ) : Measurable (fun s : Clock =>
      sortedOriginalUniformTimes n (prefixOriginalUniformClock n s)) :=
    (measurable_sortedOriginalUniformTimes n).comp
      (originalUniformClockSequence_prefix_measurePreserving n).measurable
  have hS (n : ℕ) : Measurable (S n) := by
    apply measurable_pi_iff.mpr
    intro j
    exact (measurable_pi_apply (r n j)).comp
      ((measurable_observeOriginalRootedScalarHeights n).comp
        (measurable_snd.prodMk ((hObs n).comp measurable_fst)))
  have hR (n : ℕ) : Measurable (R n) := by
    apply measurable_pi_iff.mpr
    intro j
    exact continuous_eval.measurable.comp
      (measurable_snd.prodMk ((measurable_pi_apply (r n j)).comp
        ((hObs (n + 1)).comp measurable_fst)))
  have hS₀ : Measurable S₀ := measurable_pi_iff.mpr fun j =>
    (ContinuousMap.measurable_eval (t j)).comp measurable_originalMinimumRootedScalarUnitPath
  have hR₀ : Measurable R₀ := measurable_pi_iff.mpr fun j =>
    ContinuousMap.measurable_eval (t j).val
  have hScalar₁ : ∀ᵐ p ∂clockLaw.prod μ, ∀ a ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ =>
        sortedRotatedOriginalAnchoredClock n a p.1 (originalUniformClockApproxRank n t))
        atTop (𝓝 t) :=
    Measure.quasiMeasurePreserving_fst.ae
      originalUniformClockSequence_ae_rotated_anchor_approx_tendsto
  have hRadial₁ : ∀ᵐ p ∂clockLaw.prod ν, ∀ t ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => sortedOriginalUniformTimes (n + 1)
        (prefixOriginalUniformClock (n + 1) p.1) (originalUniformClockApproxRank n t))
          atTop (𝓝 t) :=
    Measure.quasiMeasurePreserving_fst.ae originalUniformClockSequence_ae_radial_approx_tendsto
  have hScalar : ∀ᵐ p ∂clockLaw.prod μ, Tendsto (fun n => S n p) atTop (𝓝 (S₀ p.2)) := by
    filter_upwards [hScalar₁] with p hp
    apply tendsto_pi_nhds.mpr
    intro j
    have ha : (a p.2).val ∈ Ico (0 : ℝ) 1 :=
      ⟨(a p.2).2.1, originalScalarUnitMinimumTime_lt_one p.2⟩
    have ht := hp (a p.2).val ha (t j).val (t j).property
    let C (u : ℝ) := originalMinimumRootedScalarUnitPath p.2 (projIcc 0 1 zero_le_one u)
    have hC : Continuous C :=
      (originalMinimumRootedScalarUnitPath p.2).continuous.comp continuous_projIcc
    have hLim := (hC.continuousAt (x := (t j).val)).tendsto.comp ht
    have hProj : C (t j).val = S₀ p.2 j := by
      change originalMinimumRootedScalarUnitPath p.2 (projIcc 0 1 zero_le_one (t j).val) = _
      rw [projIcc_of_mem zero_le_one (t j).property]
    rw [hProj] at hLim
    convert hLim using 1
    funext n
    unfold S observeOriginalRootedScalarHeights readOriginalRootedScalarClockHeights
      sortedRotatedOriginalAnchoredClock C originalMinimumRootedScalarUnitPath a
    rw [originalScalarUnitMinimumTime_coe_circle]
    have hSort :
        sortedOriginalUniformTimes (n + 1) (originalClockRotate
          (originalScalarUnitMinimumTime p.2).val ∘ Fin.cons 0
            (sortedOriginalUniformTimes n (prefixOriginalUniformClock n p.1))) =
        sortedOriginalUniformTimes (n + 1) (originalClockRotate
          (originalScalarUnitMinimumTime p.2).val ∘ Fin.cons 0
            (prefixOriginalUniformClock n p.1)) := by
      let σ := Tuple.sort (prefixOriginalUniformClock n p.1)
      let τ : Equiv.Perm (Fin (n + 1)) :=
        (finSuccEquiv n).trans ((Equiv.optionCongr σ).trans (finSuccEquiv n).symm)
      let u := originalClockRotate (originalScalarUnitMinimumTime p.2).val ∘
        (Fin.cons 0 (prefixOriginalUniformClock n p.1))
      have hReindex : (originalClockRotate (originalScalarUnitMinimumTime p.2).val ∘
          Fin.cons 0 (sortedOriginalUniformTimes n (prefixOriginalUniformClock n p.1))) =
            u ∘ τ := by
        funext i
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [u, τ]
        · simp [u, τ, σ, sortedOriginalUniformTimes]
      rw [hReindex]
      exact Tuple.comp_perm_comp_sort_eq_comp_sort (f := u) (σ := τ)
    rw [hSort]
    rfl
  have hRadial : ∀ᵐ p ∂clockLaw.prod ν, Tendsto (fun n => R n p) atTop (𝓝 (R₀ p.2)) := by
    filter_upwards [hRadial₁] with p hp
    apply tendsto_pi_nhds.mpr
    intro j
    exact p.2.continuous.continuousAt.tendsto.comp (hp (t j).val (t j).property)
  obtain ⟨c, hc⟩ := boundedNNRealGridTest_bound f
  have hScalarInt := tendsto_lintegral_of_dominated_convergence (μ := clockLaw.prod μ)
    (F := fun n p => G (S n p)) (f := fun p => G (S₀ p.2)) (fun _ => (c : ℝ≥0∞))
    (fun n => hG.comp (hS n))
    (fun _ => ae_of_all _ fun _ => ENNReal.coe_le_coe.mpr (hc _))
    (by simp)
    (hScalar.mono fun p hp =>
      (ENNReal.continuous_coe.comp f.continuous).continuousAt.tendsto.comp hp)
  have hRadialInt := tendsto_lintegral_of_dominated_convergence (μ := clockLaw.prod ν)
    (F := fun n p => G (R n p)) (f := fun p => G (R₀ p.2)) (fun _ => (c : ℝ≥0∞))
    (fun n => hG.comp (hR n))
    (fun _ => ae_of_all _ fun _ => ENNReal.coe_le_coe.mpr (hc _))
    (by simp)
    (hRadial.mono fun p hp =>
      (ENNReal.continuous_coe.comp f.continuous).continuousAt.tendsto.comp hp)
  have hEqual (n : ℕ) :
      (∫⁻ p, G (S n p) ∂clockLaw.prod μ) = ∫⁻ p, G (R n p) ∂clockLaw.prod ν := by
    have hLeft : Measurable (fun p => G (S n p)) := hG.comp (hS n)
    have hRight : Measurable (fun p => G (R n p)) := hG.comp (hR n)
    rw [lintegral_prod (fun p => G (S n p)) hLeft.aemeasurable,
      lintegral_prod (fun p => G (R n p)) hRight.aemeasurable]
    exact originalScalarRadial_infiniteSampleHeights_lintegral n
      (fun x => G (fun j => x (r n j)))
      (hG.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply (r n j)))
  have hSame : (∫⁻ p, G (S₀ p.2) ∂clockLaw.prod μ) = ∫⁻ p, G (R₀ p.2) ∂clockLaw.prod ν := by
    have hRadialInt' : Tendsto (fun n => ∫⁻ p, G (S n p) ∂clockLaw.prod μ) atTop
        (𝓝 (∫⁻ p, G (R₀ p.2) ∂clockLaw.prod ν)) := by simpa only [hEqual] using hRadialInt
    exact tendsto_nhds_unique hScalarInt hRadialInt'
  have hLeft : Measurable (fun p : Clock × ScalarPath => G (S₀ p.2)) :=
    hG.comp (hS₀.comp measurable_snd)
  have hRight : Measurable (fun p : Clock × RadialPath => G (R₀ p.2)) :=
    hG.comp (hR₀.comp measurable_snd)
  rw [lintegral_prod (fun p => G (S₀ p.2)) hLeft.aemeasurable,
    lintegral_prod (fun p => G (R₀ p.2)) hRight.aemeasurable] at hSame
  change (∫⁻ _ : Clock, (∫⁻ e, G (S₀ e) ∂μ) ∂clockLaw) =
    (∫⁻ _ : Clock, (∫⁻ e, G (R₀ e) ∂ν) ∂clockLaw) at hSame
  simpa only [lintegral_const, measure_univ, mul_one] using hSame

end WP.V5.Brownian.MeasuredReroot
