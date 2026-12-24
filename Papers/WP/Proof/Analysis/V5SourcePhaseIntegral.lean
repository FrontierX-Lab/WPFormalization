import Papers.WP.Proof.Analysis.V5AnalyticWeightedAverage
import Papers.WP.Proof.Analysis.V5ComplexSegmentTaylor

noncomputable section
namespace WP.Analysis.V5
open Set MeasureTheory

/-- The source finite-segment integral, with its actual diagonal value. -/
def sourceSecondIntegral (S x : ℂ → ℂ) (v : ℂ × ℂ) : ℂ :=
  ∫ t : ℝ in (0)..1,
    ((1-t:ℝ):ℂ)*iteratedDeriv 2 S (x v.2+(t:ℂ)*(v.1-x v.2))

lemma sourceSecondIntegral_analytic (S x : ℂ → ℂ) (hS : AnalyticAt ℂ S 0)
    (hx : AnalyticAt ℂ x 0) (hx0 : x 0 = 0) :
    AnalyticAt ℂ (sourceSecondIntegral S x) 0 := by
  let A : ℝ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun t =>
    (((1-t:ℝ):ℂ) • ContinuousLinearMap.id ℂ ℂ).prodMap
      ((t:ℂ) • ContinuousLinearMap.id ℂ ℂ)
  let w : ℝ → ℂ := fun t => ((1-t:ℝ):ℂ)
  have hw : Continuous w := Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)
  have hwB (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖w t‖ ≤ 1 := by
    dsimp [w]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]
  have hA : Continuous A := by
    exact Continuous.prod_mapL ℂ (hw.smul continuous_const)
      (Complex.continuous_ofReal.smul continuous_const)
  have hAB (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖A t‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    have htB : ‖(t:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact ht.2
    change ‖(w t*v.1,(t:ℂ)*v.2)‖ ≤ 1*‖v‖
    rw [Prod.norm_def,one_mul]
    apply max_le
    · exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (hwB t ht) (norm_nonneg _)).trans
        (by simp only [one_mul]; exact norm_fst_le v))
    · exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right htB (norm_nonneg _)).trans
        (by simp only [one_mul]; exact norm_snd_le v))
  have hD : AnalyticAt ℂ (iteratedDeriv 2 S) 0 := by
    simpa only [iteratedDeriv_eq_iterate] using hS.iterated_deriv 2
  have hg : AnalyticAt ℂ (fun v : ℂ × ℂ => iteratedDeriv 2 S (v.1+v.2)) 0 := by
    have hD' : AnalyticAt ℂ (iteratedDeriv 2 S) ((0:ℂ × ℂ).1+(0:ℂ × ℂ).2) := by simpa using hD
    exact hD'.comp (f := fun v : ℂ × ℂ => v.1+v.2) (analyticAt_fst.add analyticAt_snd)
  have hmean := analyticAt_interval_weighted_average_contractions _ hg A hA hAB w hw hwB
  have hmap : AnalyticAt ℂ (fun v : ℂ × ℂ => (x v.2,v.1)) 0 :=
    (hx.comp (f := fun v : ℂ × ℂ => v.2) analyticAt_snd).prod analyticAt_fst
  have hmean' : AnalyticAt ℂ
      (fun v : ℂ × ℂ => ∫ t : ℝ in (0)..1,
        (w t) • iteratedDeriv 2 S ((A t (x v.2,v.1)).1+(A t (x v.2,v.1)).2)) 0 := by
    have hbase : AnalyticAt ℂ
        (fun v : ℂ × ℂ => ∫ t : ℝ in (0)..1,
          (w t) • iteratedDeriv 2 S ((A t v).1+(A t v).2)) (x 0,0) := by
      rw [hx0]
      exact hmean
    exact hbase.comp (f := fun v : ℂ × ℂ => (x v.2,v.1)) hmap
  convert hmean' using 1
  funext v
  apply intervalIntegral.integral_congr
  intro t _
  change ((1-t:ℝ):ℂ)*iteratedDeriv 2 S (x v.2+(t:ℂ)*(v.1-x v.2)) =
    ((1-t:ℝ):ℂ)*iteratedDeriv 2 S ((((1-t:ℝ):ℂ)*x v.2)+(t:ℂ)*v.1)
  congr 2
  push_cast
  ring

lemma sourceSecondIntegral_zero (S x : ℂ → ℂ) (hx0 : x 0 = 0) :
    sourceSecondIntegral S x 0 = iteratedDeriv 2 S 0/2 := by
  simp only [sourceSecondIntegral,Prod.fst_zero,Prod.snd_zero,hx0,mul_zero,sub_zero,add_zero]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal]
  have hi : (∫ t : ℝ in (0)..1, 1-t) = (1/2:ℝ) := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => 1) (g := fun t : ℝ => t)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
    norm_num
  rw [hi]
  push_cast
  ring

end WP.Analysis.V5
