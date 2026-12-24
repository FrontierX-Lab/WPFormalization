import Math.Geometry.EuclideanGaussGreen.RotatedComponents
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology ENNReal MeasureTheory Manifold

namespace WP.Geometry.Classical

private structure AlignmentPartition (F : ℂ → ℂ) (ε : ℝ) where
  points : Finset ℂ
  direction : points → Circle
  weight : points → ℂ → ℝ
  smooth_weight : ∀ i, ContDiff ℝ 1 (weight i)
  nonneg_weight : ∀ i z, 0 ≤ weight i z
  sum_weight : ∀ z ∈ tsupport F, ∑ i : points, weight i z = 1
  aligned : ∀ i z, weight i z ≠ 0 → rotatedComponentSum (direction i) (F z) < ‖F z‖ + ε

private theorem exists_alignment_partition {F : ℂ → ℂ} (hF : Continuous F)
    (hc : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) : Nonempty (AlignmentPartition F ε) := by
  classical
  choose a ha using fun z : ℂ => exists_rotatedComponentSum_eq_norm (F z)
  let U (z : ℂ) : Set ℂ := {w | rotatedComponentSum (a z) (F w) < ‖F w‖ + ε}
  have hU (z : ℂ) : IsOpen (U z) :=
    isOpen_lt ((rotatedComponentSum_continuous (a z)).comp hF)
      (hF.norm.add continuous_const)
  have hSelf (z : ℂ) : z ∈ U z := by
    change rotatedComponentSum (a z) (F z) < ‖F z‖ + ε
    rw [ha z]
    exact lt_add_of_pos_right _ hε
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U hU
    (fun z _ => mem_iUnion.mpr ⟨z, hSelf z⟩)
  have hCover : tsupport F ⊆ ⋃ i : t, U i.val := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hz)
    obtain ⟨hit, hiz⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hit⟩, hiz⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ)
    (isClosed_tsupport F) (fun i : t => U i.val) (fun i => hU i.val) hCover
  refine ⟨⟨t, fun i => a i.val, fun i z => ρ i z, ?_, ρ.nonneg, ?_, ?_⟩⟩
  · intro i
    exact (ρ i).contMDiff.contDiff.of_le (by simp)
  · intro z hz
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hz
  · intro i z hi
    exact hρ i (subset_tsupport _ hi)

/-- A finite smooth localization aligns each test piece with one constant unit
frame. The error is integrated only on the actual support of the original field. -/
private theorem abs_integral_divergence_le_with_alignment_error
    (E : Set ℂ) (hE : MeasurableSet E)
    (hfront : ∀ K : Set ℂ, IsCompact K →
      (μH[1] : Measure ℂ) (frontier E ∩ K) ≠ ∞)
    (F : ℂ → ℂ) (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (ε : ℝ) (hε : 0 < ε) :
    |∫ z in E, compactTestDivergence F z| ≤
      (∫ z in frontier E, ‖F z‖ ∂(μH[1] : Measure ℂ)) +
      ((μH[1] : Measure ℂ) (frontier E ∩ tsupport F)).toReal * ε := by
  classical
  let S := tsupport F
  have hS : IsClosed S := isClosed_tsupport F
  let ν := (μH[1] : Measure ℂ).restrict (frontier E ∩ S)
  let : IsFiniteMeasure ν := ⟨by
    change (μH[1] : Measure ℂ).restrict (frontier E ∩ S) univ < ∞
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (hfront S hc)⟩
  obtain ⟨P⟩ := exists_alignment_partition hF.continuous hc hε
  let t := P.points
  let Fpiece (i : t) (z : ℂ) : ℂ := P.weight i z • F z
  let Cpiece (i : t) (z : ℂ) : ℝ := rotatedComponentSum (P.direction i) (Fpiece i z)
  have hSmooth (i : t) : ContDiff ℝ 1 (Fpiece i) := (P.smooth_weight i).smul hF
  have hComp (i : t) : HasCompactSupport (Fpiece i) := by
    apply hc.mono'
    intro z hz
    apply subset_closure
    intro hf
    apply hz
    change P.weight i z • F z = 0
    rw [hf, smul_zero]
  have hDecompose : F = fun z => ∑ i : t, Fpiece i z := by
    funext z
    by_cases hz : z ∈ S
    · calc
        F z = (∑ i : t, P.weight i z) • F z := by rw [P.sum_weight z hz, one_smul]
        _ = ∑ i : t, Fpiece i z := by rw [Finset.sum_smul]
    · have hZero : F z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [Fpiece, hZero]
  have hDerivative (z : ℂ) :
      fderiv ℝ F z = ∑ i : t, fderiv ℝ (Fpiece i) z := by
    nth_rw 1 [hDecompose]
    exact fderiv_fun_sum (fun i _ => hSmooth i |>.differentiable (by norm_num) z)
  have hDivergence :
      compactTestDivergence F = fun z => ∑ i : t, compactTestDivergence (Fpiece i) z := by
    funext z
    change Complex.reCLM (fderiv ℝ F z 1) + Complex.imCLM (fderiv ℝ F z Complex.I) =
      ∑ i : t, (Complex.reCLM (fderiv ℝ (Fpiece i) z 1) +
        Complex.imCLM (fderiv ℝ (Fpiece i) z Complex.I))
    rw [hDerivative]
    simp only [sum_apply, map_sum, Finset.sum_add_distrib]
  have hDpiece (i : t) : IntegrableOn (compactTestDivergence (Fpiece i)) E :=
    (integrable_compactTest_divergence (Fpiece i) (hSmooth i) (hComp i)).integrableOn
  have hCpiece (i : t) : IntegrableOn (Cpiece i) (frontier E) (μH[1] : Measure ℂ) :=
    integrableOn_frontier_rotatedComponentSum E hfront (Fpiece i) (hSmooth i).continuous
      (hComp i) (P.direction i)
  have hBound (i : t) :
      |∫ z in E, compactTestDivergence (Fpiece i) z| ≤
        ∫ z in frontier E, Cpiece i z ∂(μH[1] : Measure ℂ) :=
    abs_integral_divergence_le_rotatedComponentSum E hE hfront (Fpiece i)
      (hSmooth i) (hComp i) (P.direction i)
  let err : ℂ → ℝ := S.indicator (fun _ => ε)
  have hErr : IntegrableOn err (frontier E) (μH[1] : Measure ℂ) := by
    apply (integrable_indicator_iff hS.measurableSet).mpr
    rw [IntegrableOn, Measure.restrict_restrict hS.measurableSet, inter_comm]
    exact (integrable_const ε : Integrable (fun _ : ℂ => ε) ν)
  have hErrIntegral :
      (∫ z in frontier E, err z ∂(μH[1] : Measure ℂ)) =
        ((μH[1] : Measure ℂ) (frontier E ∩ S)).toReal * ε := by
    change (∫ z, S.indicator (fun _ => ε) z ∂(μH[1] : Measure ℂ).restrict (frontier E)) = _
    rw [integral_indicator hS.measurableSet, Measure.restrict_restrict hS.measurableSet, inter_comm]
    rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ]
  have hPointwise (z : ℂ) : (∑ i : t, Cpiece i z) ≤ ‖F z‖ + err z := by
    by_cases hz : z ∈ S
    · have hLocal (i : t) :
          Cpiece i z ≤ P.weight i z * (‖F z‖ + ε) := by
        change rotatedComponentSum (P.direction i) (P.weight i z • F z) ≤ _
        rw [rotatedComponentSum_smul _ _ (P.nonneg_weight i z)]
        by_cases hi : P.weight i z = 0
        · rw [hi, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (P.aligned i z hi).le (P.nonneg_weight i z)
      calc
        _ ≤ ∑ i : t, P.weight i z * (‖F z‖ + ε) := Finset.sum_le_sum (fun i _ => hLocal i)
        _ = _ := by rw [← Finset.sum_mul, P.sum_weight z hz, one_mul, show err z = ε from
          indicator_of_mem hz _]
    · have hZero : F z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [Cpiece, Fpiece, hZero, err, hz, rotatedComponentSum]
  have hFn : IntegrableOn (fun z => ‖F z‖) (frontier E) (μH[1] : Measure ℂ) :=
    integrableOn_frontier_compactTest_norm E hfront F hF.continuous hc
  calc
    |∫ z in E, compactTestDivergence F z| =
        |∑ i : t, ∫ z in E, compactTestDivergence (Fpiece i) z| := by
      rw [hDivergence, integral_finsetSum _ (fun i _ => hDpiece i)]
    _ ≤ ∑ i : t, |∫ z in E, compactTestDivergence (Fpiece i) z| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : t, ∫ z in frontier E, Cpiece i z ∂(μH[1] : Measure ℂ) :=
      Finset.sum_le_sum fun i _ => hBound i
    _ = ∫ z in frontier E, (∑ i : t, Cpiece i z) ∂(μH[1] : Measure ℂ) :=
      (integral_finsetSum _ fun i _ => hCpiece i).symm
    _ ≤ ∫ z in frontier E, ‖F z‖ + err z ∂(μH[1] : Measure ℂ) :=
      integral_mono (integrable_finsetSum _ fun i _ => hCpiece i) (hFn.add hErr) hPointwise
    _ = _ := by rw [integral_add hFn hErr, hErrIntegral]

/-- Exact frozen compact-test Euclidean Gauss–Green estimate. The two
integrability conclusions and the coefficient one use the literal measures. -/
theorem compact_test_divergence_boundary_bound :
  ∀ E : Set ℂ, MeasurableSet E →
    (∀ K : Set ℂ, IsCompact K →
      (Measure.hausdorffMeasure 1 : Measure ℂ) (frontier E ∩ K) ≠ ⊤) →
    ∀ F : ℂ → ℂ, ContDiff ℝ 1 F → HasCompactSupport F →
      IntegrableOn (fun z : ℂ => (fderiv ℝ F z 1).re + (fderiv ℝ F z Complex.I).im) E ∧
      IntegrableOn (fun z : ℂ => ‖F z‖) (frontier E)
        (Measure.hausdorffMeasure 1 : Measure ℂ) ∧
      |∫ z in E, (fderiv ℝ F z 1).re + (fderiv ℝ F z Complex.I).im| ≤
        ∫ z in frontier E, ‖F z‖ ∂(Measure.hausdorffMeasure 1 : Measure ℂ)
 := by
  intro E hE hfront F hF hc
  refine ⟨(integrable_compactTest_divergence F hF hc).integrableOn,
    integrableOn_frontier_compactTest_norm E hfront F hF.continuous hc, ?_⟩
  let B : ℝ := ∫ z in frontier E, ‖F z‖ ∂(μH[1] : Measure ℂ)
  let C : ℝ := ((μH[1] : Measure ℂ) (frontier E ∩ tsupport F)).toReal
  have hContinuous : Continuous (fun ε : ℝ => B + C * ε) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hLimit : Tendsto (fun ε : ℝ => B + C * ε) (𝓝[>] (0 : ℝ)) (𝓝 B) := by
    have hAt : Tendsto (fun ε : ℝ => B + C * ε) (𝓝[>] (0 : ℝ)) (𝓝 (B + C * 0)) :=
      hContinuous.continuousWithinAt
    rwa [mul_zero, add_zero] at hAt
  change |∫ z in E, compactTestDivergence F z| ≤ B
  apply ge_of_tendsto hLimit
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact abs_integral_divergence_le_with_alignment_error E hE hfront F hF hc ε hε

end WP.Geometry.Classical
