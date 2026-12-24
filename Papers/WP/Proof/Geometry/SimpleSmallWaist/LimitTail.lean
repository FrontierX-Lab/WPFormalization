import Papers.WP.Proof.Geometry.SimpleSmallWaist.SmallTail
import Papers.WP.Proof.Geometry.SimpleTruncatedMoments.Definitions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators ENNReal Topology
universe u v
namespace WP.V5.Stage1.SmallWaist
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.CoefficientsVolume.SimpleWaist

/-- Same source simple limiting integrand, with P=2pi², x=XR(densityY
lambda), the physical length Jacobian, and every repetition in J_W. -/
def limitIntegrand (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (W : ℝ→ℝ) (t : ℝ) : ℝ :=
  simpleWaistWeight W t*(t*positivePlanarDensity P G lam t)

lemma waist_jacobian_integrable_box (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W)
    (hsupport : HasCompactSupport W) (heven : ∀t : ℝ,W (-t)=W t) (L0 : ℝ) :
    IntegrableOn (fun t => t*|simpleWaistWeight W t|) (Icc (0 : ℝ) L0) := by
  obtain ⟨C,hC,hlog⟩ := simple_waist_logarithmic_bound_proof W hsmooth hsupport heven
  obtain ⟨D,hD,hbox⟩ := waist_weight_box_bound W hsmooth.continuous hsupport 1 (by norm_num)
  let B : ℝ := C+(|L0|+1)*D
  have hbound (t : ℝ) (ht : t∈Icc (0 : ℝ) L0) : t*|simpleWaistWeight W t|≤B := by
    by_cases hz : t=0
    · subst t
      simp only [zero_mul]
      dsimp only [B]
      positivity
    have htp : 0<t := lt_of_le_of_ne ht.1 (Ne.symm hz)
    by_cases ht1 : t≤1
    · have hm := logarithmic_cutoff_monotone t 1 htp ht1 le_rfl
      simp only [Real.log_one,abs_zero,add_zero,one_mul] at hm
      have hh := mul_le_mul_of_nonneg_left (hlog t ⟨htp,ht1⟩) ht.1
      have hh' := mul_le_mul_of_nonneg_left hm hC.le
      dsimp only [B]
      nlinarith only [hh,hh',show 0≤(|L0|+1)*D by positivity]
    · have hh := mul_le_mul_of_nonneg_left (hbox t (le_of_not_ge ht1)) ht.1
      have hT := mul_le_mul_of_nonneg_right (ht.2.trans (le_abs_self L0)) hD.le
      dsimp only [B]
      nlinarith only [hh,hT,hC,hD]
  have hb : IntegrableOn (fun _ : ℝ => B) (Icc (0 : ℝ) L0) :=
    continuousOn_const.integrableOn_Icc
  apply hb.mono' (waist_integrand_measurable W hsmooth.continuous.measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht.1 (abs_nonneg _))]
  exact hbound t ht

/-- A genuine numerical sequence supplies continuity of the literal
limit Jacobian. No boundary regularity or limiting-density field is added. -/
lemma limiting_jacobian_continuousOn (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (hlam : 0<lam) (L0 : ℝ) (hL0 : 0≤L0) :
    ContinuousOn (fun t => t*positivePlanarDensity P G lam t) (Icc (0 : ℝ) L0) := by
  let ns (j : ℕ) := ⌊lam*(j : ℝ)⌋₊
  have hd : Tendsto (fun j : ℕ => (ns j : ℝ)/(j : ℝ)) atTop (𝓝 lam) := by
    simpa only [ns,Function.comp_def] using (tendsto_nat_floor_mul_div_atTop hlam.le).comp tendsto_natCast_atTop_atTop
  have hu := planar_jacobian_uniform P G id ns tendsto_id lam hlam hd L0 hL0
  exact hu.continuousOn (Frequently.of_forall fun j => (planar_jacobian_continuous P j (ns j)).continuousOn)

lemma limit_integrand_abs_upper (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (W : ℝ→ℝ) (t M : ℝ) (ht : 0≤t)
    (hD : |positivePlanarDensity P G lam t|≤M) :
    |limitIntegrand P G lam W t|≤M*(t*|simpleWaistWeight W t|) := by
  unfold limitIntegrand
  rw [abs_mul,abs_mul,abs_of_nonneg ht]
  have h := mul_le_mul_of_nonneg_left hD (mul_nonneg (abs_nonneg (simpleWaistWeight W t)) ht)
  convert h using 1 <;> ring

lemma limit_integrand_integrable_box (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (hlam : 0<lam) (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W)
    (hsupport : HasCompactSupport W) (heven : ∀t : ℝ,W (-t)=W t)
    (L0 : ℝ) (hL0 : 0≤L0) :
    IntegrableOn (limitIntegrand P G lam W) (Icc (0 : ℝ) L0) := by
  obtain ⟨M,hM,hMb⟩ := limiting_planar_density_bound P G lam hlam L0
  have hj := limiting_jacobian_continuousOn P G lam hlam L0 hL0
  have hw := waist_jacobian_integrable_box W hsmooth hsupport heven L0
  apply (hw.const_mul M).mono'
    ((waist_weight_measurable W hsmooth.continuous.measurable).aestronglyMeasurable.mul
      (hj.aestronglyMeasurable measurableSet_Icc))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  exact limit_integrand_abs_upper P G lam W t M ht.1 (hMb t ht)

/-- The same d² logarithmic estimate controls the removed LIMITING
integral uniformly for lambda in the original compact density interval. -/
theorem limiting_small_waist_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (heven : ∀t : ℝ,W (-t)=W t) (a b : ℝ) (ha : 0<a) :
    ∃C : ℝ,0<C ∧ ∀lam∈Icc a b,∀d∈Icc (0 : ℝ) 1,
      IntegrableOn (limitIntegrand P G lam W) (Icc (0 : ℝ) d) ∧
      (∫t in Icc 0 d,|limitIntegrand P G lam W t|)≤C*d^2*(1+|Real.log d|) := by
  obtain ⟨M,hM,hMb⟩ := limiting_planar_density_compact_upper P G a b ha 1
  obtain ⟨B,hB,hBbound⟩ := simple_waist_integrated_cutoff_proof W hsmooth hsupport heven
  refine ⟨M*B,mul_pos hM hB,?_⟩
  intro lam hlam d hd
  have hi := limit_integrand_integrable_box P G lam (ha.trans_le hlam.1) W hsmooth hsupport heven d hd.1
  refine ⟨hi,?_⟩
  have hs : (∫t in Icc 0 d,t*|simpleWaistWeight W t|)≤B*d^2*(1+|Real.log d|) := by
    by_cases hd0 : d=0
    · subst d
      simp
    have hdp : 0<d := lt_of_le_of_ne hd.1 (Ne.symm hd0)
    have hh := hBbound d ⟨hdp,hd.2⟩
    rw [intervalIntegral.integral_of_le hd.1,←integral_Icc_eq_integral_Ioc] at hh
    exact hh
  calc
    _ ≤ ∫t in Icc 0 d,M*(t*|simpleWaistWeight W t|) := by
      apply integral_mono_ae hi.abs ((waist_jacobian_integrable_box W hsmooth hsupport heven d).const_mul M)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact limit_integrand_abs_upper P G lam W t M ht.1 (hMb lam hlam t ⟨ht.1,ht.2.trans hd.2⟩)
    _ = M*(∫t in Icc 0 d,t*|simpleWaistWeight W t|) := integral_const_mul _ _
    _ ≤ M*(B*d^2*(1+|Real.log d|)) := mul_le_mul_of_nonneg_left hs hM.le
    _ = _ := by ring

lemma truncated_limitMean_eq_integral (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (W : ℝ→ℝ) (d L0 : ℝ) :
    WP.V5.Stage1.SimpleTruncatedMoments.limitMean P G lam W d L0=
      ∫t in Icc d L0,limitIntegrand P G lam W t := by
  unfold WP.V5.Stage1.SimpleTruncatedMoments.limitMean limitIntegrand positivePlanarDensity
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by ring

lemma logarithmic_cutoff_tendsto_zero :
    Tendsto (fun d : ℝ => d^2*(1+|Real.log d|)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun d : ℝ => d^2) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ)≠0)] using hid.pow 2
  have hh := (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : 0<(2 : ℝ))).abs
  have hlog : Tendsto (fun d : ℝ => d^2*|Real.log d|) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [Real.rpow_two,abs_mul,abs_sq,abs_zero,mul_comm] using hh
  have ht := hp.add hlog
  simp only [add_zero] at ht
  exact ht.congr (fun d => by ring)

end WP.V5.Stage1.SmallWaist
