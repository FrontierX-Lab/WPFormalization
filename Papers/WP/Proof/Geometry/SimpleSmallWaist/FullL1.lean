import Papers.WP.Proof.Geometry.SimpleSmallWaist.LimitTail
import Papers.WP.Proof.Geometry.SimpleTruncatedMoments.Complete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.SmallWaist
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.CoefficientsVolume.SimpleWaist
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.V5.Local.Joint

/-- The ORIGINAL full simple statistic: actual unoriented primitive
classes, the actual simplicity predicate, and all positive repetitions. -/
def fullStatistic {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G) (W : ℝ→ℝ)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) : ℝ :=
  ∑'γ : H.Primitive g n X,if H.simple γ then simpleWaistWeight W (H.length γ) else 0

/-- Full SAME source limiting integral, with the original lambda/(P*x)
normalization already contained in the literal positivePlanarDensity. -/
def fullLimit (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (W : ℝ→ℝ) : ℝ :=
  ∫t in Ioi 0,limitIntegrand P G lam W t

lemma waist_weight_zero_of_support_bound (W : ℝ→ℝ) (R : ℝ)
    (hzero : ∀t : ℝ,R<t → W t=0) (L : ℝ) (hL : 0<L) (hRL : R<L) :
    simpleWaistWeight W L=0 := by
  unfold simpleWaistWeight
  calc
    _ = ∑'_m : ℕ,(0 : ℝ) := by
      apply tsum_congr
      intro m
      have hm := mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ)) hL.le
      have h : R<((m : ℝ)+1)*L := by nlinarith
      rw [hzero _ h,mul_zero,zero_div]
    _ = 0 := tsum_zero


variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)

/-- Genuine finite-support identification of the full primitive tsum.
No distribution, count density or moment is an input. -/
lemma fullStatistic_eq_simpleSum (W : ℝ→ℝ) (R : ℝ)
    (hzero : ∀t : ℝ,R<t → W t=0) {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) :
    fullStatistic H W X=simpleSum H X R (simpleWaistWeight W) := by
  unfold fullStatistic simpleSum shortSimpleFamily
  rw [Finset.sum_filter]
  apply tsum_eq_sum
  intro γ hγ
  have hR : R<H.length γ := lt_of_not_ge (fun h => hγ ((H.mem_shortPrimitive X R γ).mpr h))
  have hz := waist_weight_zero_of_support_bound W R hzero _ (H.length_pos γ) hR
  split_ifs <;> simp [hz]

lemma mem_shortSimpleFamily {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (γ : H.Primitive g n X) :
    γ∈shortSimpleFamily H X L ↔ H.length γ≤L ∧ H.simple γ := by
  simp only [shortSimpleFamily,Finset.mem_filter,H.mem_shortPrimitive]

/-- Exact pointwise cutoff removal, with the endpoint d RETAINED by the
closed [d,R] statistic. The tail is the actual strict ell<d sum. -/
lemma full_truncated_abs_difference (W : ℝ→ℝ) (R : ℝ)
    (hzero : ∀t : ℝ,R<t → W t=0) (d : ℝ)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) :
    |fullStatistic H W X-WP.V5.Stage1.SimpleTruncatedMoments.statistic H W d R X|≤
      smallStatistic H W d X := by
  let sR := shortSimpleFamily H X R
  let sd := shortSimpleFamily H X d
  have hdiff : fullStatistic H W X-WP.V5.Stage1.SimpleTruncatedMoments.statistic H W d R X=
      ∑γ∈sR,if H.length γ<d then simpleWaistWeight W (H.length γ) else 0 := by
    rw [fullStatistic_eq_simpleSum H W R hzero X]
    unfold WP.V5.Stage1.SimpleTruncatedMoments.statistic WP.V5.Stage1.SimpleTruncatedMoments.lengthTest simpleSum
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro γ hγ
    have hR := ((mem_shortSimpleFamily H X R γ).mp hγ).1
    by_cases hd : H.length γ<d
    · simp [Set.indicator,hR,hd,not_le_of_gt hd]
    · simp [Set.indicator,hR,hd,le_of_not_gt hd]
  rw [hdiff]
  have habs : (∑γ∈sR,|if H.length γ<d then simpleWaistWeight W (H.length γ) else 0|)=
      ∑γ∈sR,smallWeight W d (H.length γ) := by
    apply Finset.sum_congr rfl
    intro γ _
    by_cases hd : H.length γ<d <;> simp [smallWeight,Set.indicator,hd]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [habs]
  let s := sR.filter (fun γ => γ∈sd)
  have he : (∑γ∈sR,smallWeight W d (H.length γ))=
      ∑γ∈s,smallWeight W d (H.length γ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro γ hγ hnot
    have hnotd : γ∉sd := by
      intro hd
      exact hnot (Finset.mem_filter.mpr ⟨hγ,hd⟩)
    have hnotlt : ¬H.length γ<d := by
      intro hlt
      apply hnotd
      exact (mem_shortSimpleFamily H X d γ).mpr
        ⟨hlt.le,((mem_shortSimpleFamily H X R γ).mp hγ).2⟩
    simp [smallWeight,Set.indicator,hnotlt]
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun γ hγ => (Finset.mem_filter.mp hγ).2) (fun γ _ _ => smallWeight_nonneg W d (H.length γ))

variable (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)

include T MI in
lemma fullStatistic_measurable {g n : ℕ} (hg : 1≤g) (W : ℝ→ℝ)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => fullStatistic H W X) := by
  obtain ⟨R,_M,_hR,_hM,_hb,hzero⟩ := compact_test_bounds W hsmooth.continuous hsupport
  simp_rw [fullStatistic_eq_simpleSum H W R hzero]
  exact simpleSum_real_measurable H T MI hg R _ (waist_weight_measurable W hsmooth.continuous.measurable)

lemma fullLimit_eq_box (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (W : ℝ→ℝ) (R : ℝ) (hzero : ∀t : ℝ,R<t → W t=0) :
    fullLimit P G lam W=∫t in Icc 0 R,limitIntegrand P G lam W t := by
  unfold fullLimit
  have hz : ∀t∈Ioi (0 : ℝ)\Ioc 0 R,limitIntegrand P G lam W t=0 := by
    intro t ht
    have hR : R<t := by
      have hnot := ht.2
      simp only [mem_Ioc,not_and] at hnot
      exact lt_of_not_ge (hnot ht.1)
    rw [limitIntegrand,waist_weight_zero_of_support_bound W R hzero t ht.1 hR,zero_mul]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self hz]
  exact integral_Icc_eq_integral_Ioc.symm

lemma full_limit_integrable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (hlam : 0<lam) (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W)
    (hsupport : HasCompactSupport W) (heven : ∀t : ℝ,W (-t)=W t) :
    IntegrableOn (limitIntegrand P G lam W) (Ioi (0 : ℝ)) := by
  obtain ⟨R,_M,hR,_hM,_hb,hzero⟩ := compact_test_bounds W hsmooth.continuous hsupport
  have hi := (limit_integrand_integrable_box P G lam hlam W hsmooth hsupport heven R (by linarith)).mono_set Ioc_subset_Icc_self
  apply hi.of_forall_sdiff_eq_zero measurableSet_Ioi
  intro t ht
  have hRt : R<t := by
    have hnot := ht.2
    simp only [mem_Ioc,not_and] at hnot
    exact lt_of_not_ge (hnot ht.1)
  rw [limitIntegrand,waist_weight_zero_of_support_bound W R hzero t ht.1 hRt,zero_mul]

/-- Ordinary Young inequality used only to convert the already proved
actual truncated mean square into an actual L1 estimate. -/
lemma abs_le_epsilon_add_sq_div (x e : ℝ) (he : 0<e) : |x|≤e+x^2/e := by
  have hs := sq_nonneg (|x|-e)
  have hm := mul_nonneg he.le (abs_nonneg x)
  have hh : e*|x|≤e^2+x^2 := by nlinarith [sq_abs x]
  have hh' : |x|≤(e^2+x^2)/e := (le_div_iff₀ he).mpr (by simpa only [mul_comm] using hh)
  convert hh' using 1
  field_simp

/-- True removed limiting mass on [0,d], with the exact original closed
[d,R] mean. Integrability at zero was proved before this identity. -/
lemma fullLimit_sub_truncated (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (hlam : 0<lam) (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W)
    (hsupport : HasCompactSupport W) (heven : ∀t : ℝ,W (-t)=W t)
    (R : ℝ) (hR : 1≤R) (hzero : ∀t : ℝ,R<t → W t=0)
    (d : ℝ) (hd : d∈Icc (0 : ℝ) 1) :
    fullLimit P G lam W-WP.V5.Stage1.SimpleTruncatedMoments.limitMean P G lam W d R=
      ∫t in Icc 0 d,limitIntegrand P G lam W t := by
  rw [fullLimit_eq_box P G lam W R hzero,truncated_limitMean_eq_integral]
  have hfull := limit_integrand_integrable_box P G lam hlam W hsmooth hsupport heven R (by linarith)
  have hdR : d≤R := hd.2.trans hR
  have hleft : IntervalIntegrable (limitIntegrand P G lam W) volume 0 d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hd.1).mpr
      (hfull.mono_set (Icc_subset_Icc le_rfl hdR))
  have hright : IntervalIntegrable (limitIntegrand P G lam W) volume d R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hdR).mpr
      (hfull.mono_set (Icc_subset_Icc hd.1 le_rfl))
  have hadd := intervalIntegral.integral_add_adjacent_intervals hleft hright
  rw [intervalIntegral.integral_of_le hd.1,intervalIntegral.integral_of_le hdR,
    intervalIntegral.integral_of_le (by linarith : 0≤R)] at hadd
  simp_rw [←integral_Icc_eq_integral_Ioc] at hadd
  linarith only [hadd]

variable (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain)

include B MI in
/-- The already proved ACTUAL truncated mean square implies ACTUAL L1;
there is no supplied moment, variance or count-density assumption. -/
theorem truncated_mean_abs_zero (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (heven : ∀t : ℝ,W (-t)=W t) (d R : ℝ) (hd : 0<d) :
    Tendsto (fun j => ∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
      |WP.V5.Stage1.SimpleTruncatedMoments.normalizedStatistic H W d R X-
        WP.V5.Stage1.SimpleTruncatedMoments.limitMean P G lam W d R|
        ∂wpProbability G (gs j) (ns j)) atTop (𝓝 (0 : ℝ)) := by
  let a := WP.V5.Stage1.SimpleTruncatedMoments.limitMean P G lam W d R
  have hsq := WP.V5.Stage1.SimpleTruncatedMoments.truncated_mean_square_zero H T A AC B MI
    gs ns hg lam hlam hdensity W hsmooth hsupport heven d R hd
  have hmem := WP.V5.Stage1.SimpleTruncatedMoments.normalized_eventually_memLp_two H T A AC B MI
    gs ns hg lam hlam hdensity W hsmooth hsupport d R hd
  have hprob := WP.V5.Stage1.SimpleTruncatedMoments.eventual_wp_probability (G:=G) gs ns hg lam hlam hdensity
  apply Metric.tendsto_nhds.2
  intro e he
  filter_upwards [hprob,hmem,Metric.tendsto_nhds.mp hsq (e^2/4) (by positivity)] with j hp hm hs
  let := hp
  let F (X : G.Moduli (gs j) (ns j) (fun _ => 0)) :=
    WP.V5.Stage1.SimpleTruncatedMoments.normalizedStatistic H W d R X-a
  have hF : MemLp F 2 (wpProbability G (gs j) (ns j)) := hm.sub (memLp_const a)
  have hFi := hF.integrable (by norm_num : (1 : ℝ≥0∞)≤2)
  have hF2 := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  have hD := (integrable_const (e/2)).add (hF2.div_const (e/2))
  have hb : (∫X,|F X| ∂wpProbability G (gs j) (ns j))≤
      e/2+(∫X,(F X)^2 ∂wpProbability G (gs j) (ns j))/(e/2) := by
    calc
      _ ≤ ∫X,e/2+(F X)^2/(e/2) ∂wpProbability G (gs j) (ns j) :=
        integral_mono hFi.abs hD (fun X => abs_le_epsilon_add_sq_div (F X) (e/2) (by positivity))
      _ = _ := by
        have ha := integral_add (μ:=wpProbability G (gs j) (ns j)) (integrable_const (e/2)) (hF2.div_const (e/2))
        rw [ha]
        simp only [integral_const,probReal_univ,one_smul]
        congr 1
        exact integral_div (e/2) (fun X => (F X)^2)
  have hsmall : (∫X,(F X)^2 ∂wpProbability G (gs j) (ns j))<e^2/4 := by
    apply lt_of_le_of_lt (le_abs_self _)
    simpa only [Real.dist_eq,sub_zero,F,a] using hs
  have hterm : (∫X,(F X)^2 ∂wpProbability G (gs j) (ns j))/(e/2)<e/2 :=
    (div_lt_iff₀ (by positivity : 0<e/2)).mpr (by nlinarith only [hsmall])
  have hout : (∫X,|F X| ∂wpProbability G (gs j) (ns j))<e := lt_of_le_of_lt hb (by linarith only [hterm])
  have hn : 0≤(∫X,|F X| ∂wpProbability G (gs j) (ns j)) := integral_nonneg (fun X => abs_nonneg (F X))
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hn,F,a] using hout

include B MI in
/-- Actual epsilon-cutoff comparison, with one constant BEFORE every
positive cutoff d. All integrability, probability, moments and small-tail
bounds come from the genuine same-source producers. -/
theorem full_error_eventual_upper (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (heven : ∀t : ℝ,W (-t)=W t) (R : ℝ) (hR : 1≤R)
    (hzero : ∀t : ℝ,R<t → W t=0) :
    ∃C : ℝ,0<C ∧ ∀d∈Ioc (0 : ℝ) 1,∀ᶠj in atTop,
      Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
        fullStatistic H W X/(gs j : ℝ)-fullLimit P G lam W) (wpProbability G (gs j) (ns j)) ∧
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
        |fullStatistic H W X/(gs j : ℝ)-fullLimit P G lam W| ∂wpProbability G (gs j) (ns j))≤
          C*d^2*(1+|Real.log d|)+
          ∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
            |WP.V5.Stage1.SimpleTruncatedMoments.normalizedStatistic H W d R X-
              WP.V5.Stage1.SimpleTruncatedMoments.limitMean P G lam W d R| ∂wpProbability G (gs j) (ns j) := by
  obtain ⟨C1,hC1,N,hN⟩ := simple_small_waist_first_mean H T MI W hsmooth hsupport heven
    (lam/2) (lam+1) (by positivity)
  obtain ⟨C2,hC2,hC2b⟩ := limiting_small_waist_bound P G W hsmooth hsupport heven
    (lam/2) (lam+1) (by positivity)
  have hlamcomp : lam∈Icc (lam/2) (lam+1) := by constructor <;> linarith
  have hcompact : ∀ᶠj in atTop,(ns j : ℝ)/(gs j : ℝ)∈Icc (lam/2) (lam+1) :=
    hdensity.eventually (Icc_mem_nhds (by linarith) (by linarith))
  refine ⟨C1+C2,add_pos hC1 hC2,?_⟩
  intro d hd
  let a := WP.V5.Stage1.SimpleTruncatedMoments.limitMean P G lam W d R
  let c := |a-fullLimit P G lam W|
  have hc : c≤C2*d^2*(1+|Real.log d|) := by
    dsimp only [c,a]
    rw [abs_sub_comm,fullLimit_sub_truncated P G lam hlam W hsmooth hsupport heven R hR hzero d ⟨hd.1.le,hd.2⟩]
    exact abs_integral_le_integral_abs.trans (hC2b lam hlamcomp d ⟨hd.1.le,hd.2⟩).2
  have hm := WP.V5.Stage1.SimpleTruncatedMoments.normalized_eventually_memLp_two H T A AC B MI
    gs ns hg lam hlam hdensity W hsmooth hsupport d R hd.1
  have hp := WP.V5.Stage1.SimpleTruncatedMoments.eventual_wp_probability (G:=G) gs ns hg lam hlam hdensity
  filter_upwards [hg.eventually_ge_atTop (max 2 N),hcompact,hm,hp] with j hgj hρ hmj hpj
  let := hpj
  have hg2 : 2≤gs j := (le_max_left _ _).trans hgj
  have hgp : 0<(gs j : ℝ) := by exact_mod_cast (by omega : 0<gs j)
  obtain ⟨hsmall,hsmean⟩ := hN (gs j) ((le_max_right _ _).trans hgj) (ns j) hρ d ⟨hd.1.le,hd.2⟩
  let Z (X : G.Moduli (gs j) (ns j) (fun _ => 0)) :=
    WP.V5.Stage1.SimpleTruncatedMoments.normalizedStatistic H W d R X-a
  let F (X : G.Moduli (gs j) (ns j) (fun _ => 0)) := fullStatistic H W X/(gs j : ℝ)-fullLimit P G lam W
  let D (X : G.Moduli (gs j) (ns j) (fun _ => 0)) := smallStatistic H W d X/(gs j : ℝ)+|Z X|+c
  have hZi : Integrable Z (wpProbability G (gs j) (ns j)) :=
    (hmj.sub (memLp_const a)).integrable (by norm_num : (1 : ℝ≥0∞)≤2)
  have hD : Integrable D (wpProbability G (gs j) (ns j)) :=
    ((hsmall.div_const (gs j : ℝ)).add hZi.abs).add (integrable_const c)
  have hpoint (X : G.Moduli (gs j) (ns j) (fun _ => 0)) : |F X|≤D X := by
    have hdiff : |fullStatistic H W X/(gs j : ℝ)-
        WP.V5.Stage1.SimpleTruncatedMoments.normalizedStatistic H W d R X|≤ smallStatistic H W d X/(gs j : ℝ) := by
      unfold WP.V5.Stage1.SimpleTruncatedMoments.normalizedStatistic
      rw [←sub_div,abs_div,abs_of_pos hgp]
      exact div_le_div_of_nonneg_right (full_truncated_abs_difference H W R hzero d X) hgp.le
    calc
      _ = |(fullStatistic H W X/(gs j : ℝ)-
            WP.V5.Stage1.SimpleTruncatedMoments.normalizedStatistic H W d R X)+Z X+(a-fullLimit P G lam W)| := by
        dsimp only [F,Z]
        congr 1
        ring
      _ ≤ |fullStatistic H W X/(gs j : ℝ)-
            WP.V5.Stage1.SimpleTruncatedMoments.normalizedStatistic H W d R X|+|Z X|+c := by
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ D X := add_le_add (add_le_add hdiff le_rfl) le_rfl
  have hFmeas : Measurable F :=
    ((fullStatistic_measurable H T MI (by omega : 1≤gs j) W hsmooth hsupport).div_const _).sub measurable_const
  have hFi : Integrable F (wpProbability G (gs j) (ns j)) := hD.mono' hFmeas.aestronglyMeasurable
    (Eventually.of_forall fun X => by rw [Real.norm_eq_abs];exact hpoint X)
  refine ⟨hFi,?_⟩
  have hb : (∫X,|F X| ∂wpProbability G (gs j) (ns j))≤
      (∫X,smallStatistic H W d X ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)+
        (∫X,|Z X| ∂wpProbability G (gs j) (ns j))+c := by
    calc
      _ ≤ ∫X,D X ∂wpProbability G (gs j) (ns j) := integral_mono hFi.abs hD hpoint
      _ = _ := by
        have hpair := integral_add (μ:=wpProbability G (gs j) (ns j)) (hsmall.div_const (gs j : ℝ)) hZi.abs
        have hsum := integral_add (μ:=wpProbability G (gs j) (ns j))
          ((hsmall.div_const (gs j : ℝ)).add hZi.abs) (integrable_const c)
        simp only [Pi.add_apply] at hpair hsum
        dsimp only [D]
        rw [hsum,hpair,integral_div]
        simp only [integral_const,probReal_univ,one_smul]
  change (∫X,|F X| ∂wpProbability G (gs j) (ns j))≤
    (C1+C2)*d^2*(1+|Real.log d|)+(∫X,|Z X| ∂wpProbability G (gs j) (ns j))
  nlinarith only [hb,hsmean,hc]

include B MI in
/-- COMPLETE original full-simple L1 concentration. The full unoriented
primitive tsum and the full SAME limiting integral are used. Every
repetition is retained; arbitrary initial unstable/exceptional prefixes
are harmless. No mixed covariance or desired moment field is assumed. -/
theorem positive_simple_orbital_L1 (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (W : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W) (hsupport : HasCompactSupport W)
    (heven : ∀t : ℝ,W (-t)=W t) :
    IntegrableOn (limitIntegrand P G lam W) (Ioi (0 : ℝ)) ∧
    (∀ᶠj in atTop,Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      fullStatistic H W X/(gs j : ℝ)) (wpProbability G (gs j) (ns j))) ∧
    Tendsto (fun j => ∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
      |fullStatistic H W X/(gs j : ℝ)-fullLimit P G lam W| ∂wpProbability G (gs j) (ns j))
        atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨R,_M,hR,_hM,_hb,hzero⟩ := compact_test_bounds W hsmooth.continuous hsupport
  obtain ⟨C,hC,hupper⟩ := full_error_eventual_upper H T MI A AC B gs ns hg lam hlam hdensity
    W hsmooth hsupport heven R hR hzero
  refine ⟨full_limit_integrable P G lam hlam W hsmooth hsupport heven,?_,?_⟩
  · have hprob := WP.V5.Stage1.SimpleTruncatedMoments.eventual_wp_probability (G:=G) gs ns hg lam hlam hdensity
    filter_upwards [hupper 1 ⟨by norm_num,le_rfl⟩,hprob] with j hj hp
    let := hp
    have hi := hj.1.add (integrable_const (fullLimit P G lam W))
    exact hi.congr (Eventually.of_forall fun X => sub_add_cancel _ _)
  · apply Metric.tendsto_nhds.2
    intro e he
    have hfac : Tendsto (fun d : ℝ => C*d^2*(1+|Real.log d|)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero,mul_assoc] using logarithmic_cutoff_tendsto_zero.const_mul C
    have hid : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 (0 : ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
    obtain ⟨d,hdpos,hdsmall,hdF⟩ :=
      (eventually_mem_nhdsWithin.and ((Metric.tendsto_nhds.mp hid 1 (by norm_num)).and
        (Metric.tendsto_nhds.mp hfac (e/2) (by positivity)))).exists
    have hdle : d≤1 := (le_abs_self d).trans (by simpa only [Real.dist_eq,sub_zero] using hdsmall.le)
    have hdc : d∈Ioc (0 : ℝ) 1 := ⟨hdpos,hdle⟩
    have hF : C*d^2*(1+|Real.log d|)<e/2 :=
      lt_of_le_of_lt (le_abs_self _) (by simpa only [Real.dist_eq,sub_zero] using hdF)
    have ht := truncated_mean_abs_zero H T MI A AC B gs ns hg lam hlam hdensity W hsmooth hsupport heven d R hdpos
    filter_upwards [hupper d hdc,Metric.tendsto_nhds.mp ht (e/2) (by positivity)] with j hj htrunc
    have htrunc' : (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
        |WP.V5.Stage1.SimpleTruncatedMoments.normalizedStatistic H W d R X-
          WP.V5.Stage1.SimpleTruncatedMoments.limitMean P G lam W d R| ∂wpProbability G (gs j) (ns j))<e/2 :=
      lt_of_le_of_lt (le_abs_self _) (by simpa only [Real.dist_eq,sub_zero] using htrunc)
    have hout : (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
        |fullStatistic H W X/(gs j : ℝ)-fullLimit P G lam W| ∂wpProbability G (gs j) (ns j))<e :=
      lt_of_le_of_lt hj.2 (by linarith only [hF,htrunc'])
    have hn : 0≤(∫X : G.Moduli (gs j) (ns j) (fun _ => 0),
        |fullStatistic H W X/(gs j : ℝ)-fullLimit P G lam W| ∂wpProbability G (gs j) (ns j)) :=
      integral_nonneg (fun X => abs_nonneg _)
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hn] using hout

end WP.V5.Stage1.SmallWaist
