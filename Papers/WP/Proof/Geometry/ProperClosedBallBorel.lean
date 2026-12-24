import Papers.WP.Proof.Geometry.CompactProperContinuity.Functor
import Papers.WP.Proof.Geometry.ProperCostIntegrability

/-! Borel fixed-radius evaluation in the original local GHP space, using
right limits of radial averages of compact GHP observables. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace WP.V5.MeasuredGeometry

open WP.V5.MeasuredGeometry.CompactProper WP.V5.MeasuredGeometry.CompactGlobal

private theorem compactBallGHP_right_continuous (X : ProperPointedMeasured) (r : ℝ≥0) :
    ContinuousWithinAt (compactBallGHP X) (Ici r) r := by
  let : MetricSpace CompactGHP := compactClassMetric
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hEq : (fun s : ℝ≥0 => dist (compactBallGHP X s) (compactBallGHP X r)) =
      fun s => compactGHP (closedBallSpace X.toPointedMeasured s)
        (closedBallSpace X.toPointedMeasured r) :=
    funext (fun s => CompactGHPQuotient.representative_inf_eq (X.closedBall s) (X.closedBall r))
  rw [hEq]
  exact ProperCosts.self_ghp_tendsto_zero X r

private theorem continuous_compactBallTest (F : CompactGHP → ℝ)
    (hF : ∀ x y, |F x - F y| ≤ compactGHPDistance x y) : Continuous F := by
  let : MetricSpace CompactGHP := compactClassMetric
  have hL : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, compactClassMetric_dist] using hF x y
  exact hL.continuous

private def radialTest (F : CompactGHP → ℝ) (x : ProperGHP) (s : ℝ) : ℝ :=
  F (compactBallGHP (Quot.out x) s.toNNReal)

private theorem radialTest_right_continuous (F : CompactGHP → ℝ)
    (hF : ∀ x y, |F x - F y| ≤ compactGHPDistance x y) (x : ProperGHP) (r : ℝ≥0) :
    ContinuousWithinAt (radialTest F x) (Ici (r : ℝ)) (r : ℝ) := by
  have hCont := continuous_compactBallTest F hF
  have hRight : ContinuousWithinAt (fun s : ℝ≥0 => F (compactBallGHP (Quot.out x) s)) (Ici r) r :=
    hCont.continuousAt.comp_continuousWithinAt (compactBallGHP_right_continuous (Quot.out x) r)
  have hMap : MapsTo Real.toNNReal (Ici (r : ℝ)) (Ici r) := by
    intro s hs
    simpa only [mem_Ici, Real.toNNReal_coe] using Real.toNNReal_mono hs
  have hTo : Continuous Real.toNNReal := by fun_prop
  have hRight' : ContinuousWithinAt (fun s : ℝ≥0 => F (compactBallGHP (Quot.out x) s))
      (Ici r) (Real.toNNReal (r : ℝ)) := by
    simpa only [Real.toNNReal_coe] using hRight
  exact hRight'.comp hTo.continuousWithinAt hMap

private def weightedRadialTest (F : CompactGHP → ℝ) (x : ProperGHP) (s : ℝ) : ℝ :=
  Real.exp (-s) * radialTest F x s

private theorem weightedRadialTest_integrable (F : CompactGHP → ℝ)
    (hF : ∀ x y, |F x - F y| ≤ compactGHPDistance x y)
    (hUnit : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (x : ProperGHP) :
    IntegrableOn (weightedRadialTest F x) (Ioi 0) volume := by
  have hCont := continuous_compactBallTest F hF
  have hRad : Measurable (fun r : ℝ≥0 => F (compactBallGHP (Quot.out x) r)) := by
    apply ProperCosts.measurable_of_right_continuous
    intro r
    exact hCont.continuousAt.comp_continuousWithinAt
      (compactBallGHP_right_continuous (Quot.out x) r)
  have h := ProperCosts.capped_exp_integrable _ hRad (fun r => (hUnit (compactBallGHP (Quot.out x) r)).1)
  convert h using 1
  funext s
  simp [weightedRadialTest, radialTest, min_eq_right (hUnit (compactBallGHP (Quot.out x) s.toNNReal)).2]

private theorem abs_weightedIntervalTest_sub_le (F : CompactGHP → ℝ)
    (hF : ∀ x y, |F x - F y| ≤ min 1 (compactGHPDistance x y))
    (hUnit : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (a b : ℝ) (ha : 0 ≤ a) (x y : ProperGHP) :
    |(∫ s in Ioc a b, weightedRadialTest F x s) -
      (∫ s in Ioc a b, weightedRadialTest F y s)| ≤ localGHPDistance x y := by
  let X := Quot.out x
  let Y := Quot.out y
  let T := Ioc a b
  let cost (s : ℝ) := Real.exp (-s) * min 1
    (compactGHP (closedBallSpace X.toPointedMeasured s.toNNReal)
      (closedBallSpace Y.toPointedMeasured s.toNNReal))
  have hSub : T ⊆ Ioi (0 : ℝ) := fun _ hs => ha.trans_lt hs.1
  have hLip (x y : CompactGHP) : |F x-F y| ≤ compactGHPDistance x y :=
    (hF x y).trans (min_le_right _ _)
  have hx := (weightedRadialTest_integrable F hLip hUnit x).mono_set hSub
  have hy := (weightedRadialTest_integrable F hLip hUnit y).mono_set hSub
  have hCost : IntegrableOn cost (Ioi 0) volume := ProperCosts.ball_ghp_integrable X Y
  have hPos (s : ℝ) : 0 ≤ cost s := by
    apply mul_nonneg (Real.exp_pos _).le
    exact le_min zero_le_one (Classical.compact_finite_rooted_ghp
      (X.closedBall s.toNNReal) (Y.closedBall s.toNNReal) (X.closedBall s.toNNReal)).1
  have hComp (s : ℝ) : |weightedRadialTest F x s - weightedRadialTest F y s| ≤ cost s := by
    have h := hF (compactBallGHP X s.toNNReal) (compactBallGHP Y s.toNNReal)
    have hEq : compactGHPDistance (compactBallGHP X s.toNNReal) (compactBallGHP Y s.toNNReal) =
        compactGHP (closedBallSpace X.toPointedMeasured s.toNNReal)
          (closedBallSpace Y.toPointedMeasured s.toNNReal) :=
      CompactGHPQuotient.representative_inf_eq (X.closedBall s.toNNReal) (Y.closedBall s.toNNReal)
    rw [hEq] at h
    unfold weightedRadialTest radialTest
    rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  change |(∫ s in T, weightedRadialTest F x s) -
    (∫ s in T, weightedRadialTest F y s)| ≤ localGHPDistance x y
  rw [← integral_sub hx hy]
  calc
    _ ≤ ∫ s in T, |weightedRadialTest F x s - weightedRadialTest F y s| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ s in T, cost s := integral_mono (hx.sub hy).abs (hCost.mono_set hSub) hComp
    _ ≤ ∫ s in Ioi (0 : ℝ), cost s :=
      setIntegral_mono_set hCost (Eventually.of_forall hPos) (Eventually.of_forall hSub)
    _ = localGHPDistance x y := by
      have hEq := ProperZero.properGHP_representative_inf_eq X Y
      change localGHPDistance (toProperGHP X) (toProperGHP Y) = _ at hEq
      change localGHP X Y = localGHPDistance x y
      rw [← hEq]
      exact congrArg₂ localGHPDistance (Quot.out_eq x) (Quot.out_eq y)

private theorem continuous_weightedIntervalTest (F : CompactGHP → ℝ)
    (hF : ∀ x y, |F x - F y| ≤ min 1 (compactGHPDistance x y))
    (hUnit : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (a b : ℝ) (ha : 0 ≤ a) :
    Continuous (fun x => ∫ s in Ioc a b, weightedRadialTest F x s) := by
  let : MetricSpace ProperGHP := properClassMetric
  have hLip : LipschitzWith 1 (fun x => ∫ s in Ioc a b, weightedRadialTest F x s) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |(∫ s in Ioc a b, weightedRadialTest F x s) -
      (∫ s in Ioc a b, weightedRadialTest F y s)| ≤ (1 : ℝ) * localGHPDistance x y
    simpa only [one_mul] using abs_weightedIntervalTest_sub_le F hF hUnit a b ha x y
  exact hLip.continuous

private def radiusStep (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)

private theorem radiusStep_pos (n : ℕ) : 0 < radiusStep n := by
  unfold radiusStep
  positivity

private theorem radiusStep_tendsto : Tendsto radiusStep atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private def radialInterval (r : ℝ≥0) (n : ℕ) : Set ℝ := Ioc (r : ℝ) ((r : ℝ)+radiusStep n)

private theorem radialInterval_subset (r : ℝ≥0) (n : ℕ) : radialInterval r n ⊆ Ioi (0 : ℝ) :=
  fun _ hs => r.property.trans_lt hs.1

private theorem exp_neg_integrableOn_radialInterval (r : ℝ≥0) (n : ℕ) :
    IntegrableOn (fun s : ℝ => Real.exp (-s)) (radialInterval r n) volume := by
  apply IntegrableOn.mono_set _ (radialInterval_subset r n)
  simpa only [neg_mul, one_mul] using exp_neg_integrableOn_Ioi (0 : ℝ) (b := 1) zero_lt_one

private def radialWeight (r : ℝ≥0) (n : ℕ) : ℝ := ∫ s in radialInterval r n, Real.exp (-s)

private theorem radialWeight_pos (r : ℝ≥0) (n : ℕ) : 0 < radialWeight r n := by
  have hPos : 0 ≤ᵐ[volume.restrict (radialInterval r n)] fun s : ℝ => Real.exp (-s) :=
    Eventually.of_forall (fun s => (Real.exp_pos (-s)).le)
  apply (integral_pos_iff_support_of_nonneg_ae hPos (exp_neg_integrableOn_radialInterval r n)).mpr
  have hSupp : Function.support (fun s : ℝ => Real.exp (-s)) = univ := by
    ext s
    simp [Function.mem_support]
  rw [hSupp, Measure.restrict_apply_univ]
  simp [radialInterval, Real.volume_Ioc, radiusStep_pos n]

private def averagedRadialTest (F : CompactGHP → ℝ) (r : ℝ≥0) (n : ℕ) (x : ProperGHP) : ℝ :=
  (∫ s in radialInterval r n, weightedRadialTest F x s) / radialWeight r n

private theorem averagedRadialTest_tendsto (F : CompactGHP → ℝ)
    (hF : ∀ x y, |F x - F y| ≤ compactGHPDistance x y)
    (hUnit : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (r : ℝ≥0) (x : ProperGHP) :
    Tendsto (fun n => averagedRadialTest F r n x) atTop (𝓝 (radialTest F x (r : ℝ))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := radialTest F x (r : ℝ)
  have hWithin := radialTest_right_continuous F hF x r
  have hMem : (radialTest F x) ⁻¹' ball c (ε/2) ∈ 𝓝[Ici (r : ℝ)] (r : ℝ) :=
    hWithin (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨δ, hδ, hClose⟩ := Metric.mem_nhdsWithin_iff.mp hMem
  filter_upwards [radiusStep_tendsto.eventually (Iio_mem_nhds hδ)] with n hn
  let I := radialInterval r n
  let D := radialWeight r n
  have hD : 0 < D := radialWeight_pos r n
  have hBase : IntegrableOn (fun s : ℝ => Real.exp (-s)) I volume :=
    exp_neg_integrableOn_radialInterval r n
  have hFInt : IntegrableOn (weightedRadialTest F x) I volume :=
    (weightedRadialTest_integrable F hF hUnit x).mono_set (radialInterval_subset r n)
  have hDiff : IntegrableOn (fun s : ℝ => Real.exp (-s)*(radialTest F x s-c)) I volume := by
    apply (hFInt.sub (hBase.mul_const c)).congr
    exact Eventually.of_forall (fun s => (mul_sub (Real.exp (-s)) (radialTest F x s) c).symm)
  have hIntegral : (∫ s in I, weightedRadialTest F x s) - D*c =
      ∫ s in I, Real.exp (-s)*(radialTest F x s-c) := by
    change (∫ s in I, weightedRadialTest F x s) - (∫ s in I, Real.exp (-s))*c = _
    rw [← integral_mul_const, ← integral_sub hFInt (hBase.mul_const c)]
    simp only [weightedRadialTest, mul_sub]
  have hSmall (s : ℝ) (hs : s ∈ I) : |radialTest F x s-c| ≤ ε/2 := by
    have hr : (r : ℝ) < s := hs.1
    have hu : s ≤ (r : ℝ) + radiusStep n := hs.2
    have hn' : radiusStep n < δ := hn
    have hBall : s ∈ ball (r : ℝ) δ := by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.le)]
      linarith only [hu,hn']
    have h := hClose ⟨hBall,hr.le⟩
    exact (show dist (radialTest F x s) c < ε/2 from h).le
  have hIntBound : |∫ s in I, Real.exp (-s)*(radialTest F x s-c)| ≤ D*(ε/2) := by
    calc
      _ ≤ ∫ s in I, |Real.exp (-s)*(radialTest F x s-c)| := abs_integral_le_integral_abs
      _ ≤ ∫ s in I, Real.exp (-s)*(ε/2) := by
        apply setIntegral_mono_on hDiff.abs (hBase.mul_const _) measurableSet_Ioc
        intro s hs
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hSmall s hs) (Real.exp_pos _).le
      _ = _ := integral_mul_const _ _
  have hAlg : averagedRadialTest F r n x - c =
      ((∫ s in I, weightedRadialTest F x s)-D*c)/D := by
    change (∫ s in I, weightedRadialTest F x s)/D-c = _
    field_simp [hD.ne']
  rw [Real.dist_eq, hAlg, hIntegral, abs_div, abs_of_pos hD]
  exact lt_of_le_of_lt ((div_le_iff₀ hD).mpr (by simpa only [mul_comm] using hIntBound)) (half_lt_self hε)

private theorem measurable_compactBallTest (F : CompactGHP → ℝ)
    (hF : ∀ x y, |F x - F y| ≤ min 1 (compactGHPDistance x y))
    (hUnit : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (r : ℝ≥0) :
    Measurable (fun x : ProperGHP => F (compactBallGHP (Quot.out x) r)) := by
  apply measurable_of_tendsto_metrizable (f := fun n => averagedRadialTest F r n)
  · intro n
    exact ((continuous_weightedIntervalTest F hF hUnit (r : ℝ)
      ((r : ℝ)+radiusStep n) r.property).div_const (radialWeight r n)).measurable
  · rw [tendsto_pi_nhds]
    intro x
    have h := averagedRadialTest_tendsto F (fun x y => (hF x y).trans (min_le_right _ _)) hUnit r x
    simpa only [radialTest, Real.toNNReal_coe] using h

/-- Fixed-radius compact measured balls are Borel on the original local GHP
classes, including the closed ball at radius zero. -/
theorem measurable_properClosedBall (r : ℝ≥0) :
    Measurable (fun x : ProperGHP => compactBallGHP (Quot.out x) r) := by
  let : MetricSpace CompactGHP := compactClassMetric
  apply measurable_of_isOpen
  intro U hU
  by_cases hFull : U = univ
  · simp [hFull]
  have hComplement : Uᶜ.Nonempty := by
    by_contra h
    apply hFull
    apply eq_univ_of_forall
    intro x
    by_contra hx
    exact h ⟨x,hx⟩
  let F (y : CompactGHP) := min 1 (infDist y Uᶜ)
  have hLip : LipschitzWith 1 F := (lipschitz_infDist_pt Uᶜ).const_min 1
  have hUnit (x : CompactGHP) : 0 ≤ F x ∧ F x ≤ 1 :=
    ⟨le_min zero_le_one infDist_nonneg, min_le_left _ _⟩
  have hTest (x y : CompactGHP) : |F x-F y| ≤ min 1 (compactGHPDistance x y) := by
    refine le_min ?_ ?_
    · rw [abs_le]
      exact ⟨by linarith only [(hUnit x).1,(hUnit y).2],
        by linarith only [(hUnit x).2,(hUnit y).1]⟩
    · simpa only [Real.dist_eq, NNReal.coe_one, one_mul, compactClassMetric_dist] using hLip.dist_le_mul x y
  have hm := measurable_compactBallTest F hTest hUnit r
  have hPre : (fun x : ProperGHP => compactBallGHP (Quot.out x) r) ⁻¹' U =
      {x | 0 < F (compactBallGHP (Quot.out x) r)} := by
    ext x
    change compactBallGHP (Quot.out x) r ∈ U ↔ 0 < min 1 (infDist (compactBallGHP (Quot.out x) r) Uᶜ)
    have hPositive := hU.isClosed_compl.notMem_iff_infDist_pos hComplement
      (x := compactBallGHP (Quot.out x) r)
    constructor
    · intro hx
      apply lt_min zero_lt_one
      exact hPositive.mp (fun hn => hn hx)
    · intro hs
      have hn := hPositive.mpr (lt_min_iff.mp hs).2
      simpa only [mem_compl_iff, not_not] using hn
  rw [hPre]
  exact measurableSet_lt measurable_const hm

end WP.V5.MeasuredGeometry
