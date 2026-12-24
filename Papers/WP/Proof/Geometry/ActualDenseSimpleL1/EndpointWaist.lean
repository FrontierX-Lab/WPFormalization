import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.ExactEndpointPairs
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Source
import Papers.WP.Proof.Geometry.SimpleSmallWaist.OriginalAllDensityTail

/-! The original short-waist argument at the cusp endpoint, on the same
actual WP measure as the full two-edge moment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
open scoped Topology
universe u v w z

namespace WP.V5.DenseSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Spectral
open WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.SmallWaist WP.V5.Stage1.SimpleTruncatedMoments
open WP.V5.Stage1.OrbitalEndpoint WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.Stage1.RegularizedHeat.CuspDenseComplex WP.V5.CoefficientsVolume.SimpleWaist

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (Top : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H Top)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A Top)
  (B : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource B) (Slices : ClassicalBorderedSlices W0)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)

include B MI N in
/-- U.1's original two-edge mean square followed by the sharp original
short-waist removal. The count, cut volumes and normalizations are all
those of the same WP sample, and every positive repetition is retained. -/
theorem original_full_simple_endpoint_waist_l1 (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop)
    (W : ℝ → ℝ) (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (hSupp : HasCompactSupport W) (hEven : Function.Even W) :
    (∀ᶠ j in atTop, Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      fullStatistic H W X/(ns j : ℝ)) (wpProbability G (gs j) (ns j))) ∧
    Tendsto (fun j => ∫ X : G.Moduli (gs j) (ns j) (fun _ => 0),
      |fullStatistic H W X/(ns j : ℝ)-criticalSimpleFunctional P G W|
      ∂wpProbability G (gs j) (ns j)) atTop (𝓝 0) := by
  obtain ⟨R,_,hR,_,_,hzero⟩ := compact_test_bounds W hW.continuous hSupp
  let w := simpleWaistWeight W
  have hw : Measurable w := waist_weight_measurable W hW.continuous.measurable
  have hAbs : IntegrableOn (fun t => |w t| * t) (Icc (0 : ℝ) R) := by
    simpa only [w,mul_comm] using waist_jacobian_integrable_box W hW hSupp hEven R
  have hwJ : IntegrableOn (fun t => w t*t) (Icc (0 : ℝ) R) := by
    apply Integrable.mono' hAbs (hw.mul measurable_id).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change ‖w t*t‖ ≤ |w t| * t
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1]
  have hR₀ : 0 ≤ R := by linarith
  have hn := cusps_tendsto gs ns hg hd
  have hz := inverse_density_tendsto_zero gs ns hd
  let μ := fun j => wpProbability G (gs j) (ns j)
  let F (j : ℕ) (X : G.Moduli (gs j) (ns j) (fun _ => 0)) := fullStatistic H W X/(ns j : ℝ)
  let a := criticalSimpleFunctional P G W
  have hprob := actual_wp_probability_eventually (G:=G) gs ns hg hn
  have hraw := theta_zero_signed_simple_mean H Top MI gs ns (hg.eventually_ge_atTop 2)
    hn hz R hR₀ w hw hwJ
  have hF (j : ℕ) (X : G.Moduli (gs j) (ns j) (fun _ => 0)) :
      F j X = simpleSum H X R w/(ns j : ℝ) := by unfold F w; rw [fullStatistic_eq_simpleSum H W R hzero]
  have hFi : ∀ᶠ j in atTop, Integrable (F j) (μ j) := by
    filter_upwards [hraw.1] with j hj
    exact (hj.div_const (ns j : ℝ)).congr (Eventually.of_forall fun X => (hF j X).symm)
  have hF_lim : Tendsto (fun j => ∫ X, F j X ∂μ j) atTop (𝓝 a) := by
    unfold a μ
    rw [critical_simple_eq_box P G W R hzero]
    simp_rw [hF,integral_div]
    exact hraw.2
  obtain ⟨C,hC,N₀,_,hTail⟩ := original_all_density_short_waist_removal Top MI A AC B W0
    Slices M N W hW hSupp hEven 1 zero_lt_one
  have hRatio : ∀ᶠ j in atTop, (gs j : ℝ) ≤ ns j := by
    filter_upwards [hd.eventually_ge_atTop 1,hg.eventually_ge_atTop 1] with j hj hgj
    have hgR : 0 < (gs j : ℝ) := by exact_mod_cast (show 0 < gs j by omega)
    simpa only [one_mul] using (le_div_iff₀ hgR).mp hj
  refine ⟨hFi,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro e he
  have ht := logarithmic_cutoff_tendsto_zero.const_mul (2*C)
  simp only [mul_zero] at ht
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨d,hd₀,hd₁,hε⟩ :=
    (eventually_mem_nhdsWithin.and ((Metric.tendsto_nhds.mp hid 1 (by norm_num)).and
      (Metric.tendsto_nhds.mp ht (e/2) (by positivity)))).exists
  have hdpos : 0 < d := hd₀
  have hdle : d ≤ 1 := (le_abs_self d).trans (by simpa only [Real.dist_eq,sub_zero] using hd₁.le)
  let K := C*d^2*(1+|Real.log d|)
  have hK : 2*K < e/2 := by
    have h := (le_abs_self _).trans_lt (by simpa only [Real.dist_eq,sub_zero] using hε)
    convert h using 1
    dsimp [K]
    ring
  obtain ⟨hwd,CD,_,hwdB⟩ := WP.V5.Stage1.PositivePlanar.Weighted.truncated_waist_test
    W hW hSupp d R hdpos
  let u := (Icc d R).indicator w
  let m := ∫ t in Icc 0 R, u t*t*criticalPlanarDensity P G t
  let S (j : ℕ) (X : G.Moduli (gs j) (ns j) (fun _ => 0)) := simpleSum H X R u/(ns j : ℝ)
  have hU := theta_zero_signed_simple_mean H Top MI gs ns (hg.eventually_ge_atTop 2) hn hz
    R hR₀ u hwd (bounded_weight_jacobian_integrable R hR₀ u hwd CD hwdB)
  have hSi : ∀ᶠ j in atTop, Integrable (S j) (μ j) := hU.1.mono (fun _ h => h.div_const _)
  have hS_lim : Tendsto (fun j => ∫ X, S j X ∂μ j) atTop (𝓝 m) := by
    simpa only [S,μ,integral_div] using hU.2
  have hSq := original_dense_simple_wp_mean_square_zero H Top MI A AC B gs ns hg hd
    R hR₀ u hwd CD hwdB
  have hS2 := original_dense_simple_wp_mixed_second_moment H Top MI A AC B gs ns hg hd
    R hR₀ u u hwd hwd CD CD hwdB hwdB
  have hCut : Tendsto (fun j => ∫ X, |S j X-m| ∂μ j) atTop (𝓝 0) := by
    apply WP.V5.NonsimpleL2.centered_abs_tendsto_of_square μ S m hSq
    filter_upwards [hprob,hSi,hS2.1] with j hP hI hI₂
    let : IsProbabilityMeasure (μ j) := hP
    have h₂ : Integrable (fun X => (S j X)^2) (μ j) := by
      simpa only [S,div_pow,pow_two (simpleSum H _ _ _)] using hI₂.div_const ((ns j : ℝ)^2)
    exact ⟨hP,hI.aestronglyMeasurable,(centered_square_integrable_and_integral (μ j) (S j) m hI h₂).1⟩
  have hDiff : ∀ᶠ j in atTop, (∫ X, |F j X-S j X| ∂μ j) ≤ K := by
    filter_upwards [hFi,hSi,hn.eventually_ge_atTop (max 1 N₀),hRatio] with j hFiJ hSiJ hnJ hr
    obtain ⟨hTailI,hTailB⟩ := hTail (gs j) (ns j) (le_trans (le_max_right _ _) hnJ)
      (by simpa only [one_mul] using hr) d ⟨hdpos.le,hdle⟩
    have hnpos : 0 < (ns j : ℝ) := by exact_mod_cast (show 0 < ns j by omega)
    calc
      _ ≤ ∫ X, smallStatistic H W d X/(ns j : ℝ) ∂μ j := by
        apply integral_mono (hFiJ.sub hSiJ).abs (hTailI.div_const _)
        intro X
        change |fullStatistic H W X/(ns j : ℝ)-statistic H W d R X/(ns j : ℝ)| ≤ _
        rw [←sub_div,abs_div,abs_of_pos hnpos]
        exact div_le_div_of_nonneg_right (full_truncated_abs_difference H W R hzero d X) hnpos.le
      _ ≤ K := by rw [integral_div]; exact hTailB
  have ham : |m-a| ≤ K := by
    rw [abs_sub_comm]
    apply le_of_tendsto ((hF_lim.sub hS_lim).abs)
    filter_upwards [hFi,hSi,hDiff] with j hFiJ hSiJ hj
    rw [←integral_sub hFiJ hSiJ]
    exact abs_integral_le_integral_abs.trans hj
  filter_upwards [hprob,hFi,hSi,hDiff,Metric.tendsto_nhds.mp hCut (e/2) (by positivity)]
    with j hp hFiJ hSiJ hDiffJ heJ
  let : IsProbabilityMeasure (μ j) := hp
  have hPos : 0 ≤ ∫ X, |F j X-a| ∂μ j := integral_nonneg (fun _ => abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hPos]
  have hCutJ : (∫ X, |S j X-m| ∂μ j) < e/2 :=
    (le_abs_self _).trans_lt (by simpa only [Real.dist_eq,sub_zero] using heJ)
  let D (X : G.Moduli (gs j) (ns j) (fun _ => 0)) := |F j X-S j X| + |S j X-m| + |m-a|
  have hD : Integrable (fun X => |F j X-S j X|) (μ j) := (hFiJ.sub hSiJ).abs
  have hE : Integrable (fun X => |S j X-m|) (μ j) := (hSiJ.sub (integrable_const _)).abs
  have hb : (∫ X, |F j X-a| ∂μ j) ≤ (∫ X, |F j X-S j X| ∂μ j)+
      (∫ X, |S j X-m| ∂μ j)+|m-a| := by
    calc
      _ ≤ ∫ X, D X ∂μ j := by
        apply integral_mono (hFiJ.sub (integrable_const _)).abs
          ((hD.add hE).add (integrable_const _))
        intro X
        change |F j X-a| ≤ D X
        calc
          _ = |(F j X-S j X)+(S j X-m)+(m-a)| := by congr 1; ring
          _ ≤ D X := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = _ := by
        have h1 := integral_add hD hE
        have h2 := integral_add (hD.add hE) (integrable_const (μ:=μ j) |m-a|)
        simp only [Pi.add_apply] at h1 h2
        dsimp only [D]
        rw [h2,h1,integral_const,probReal_univ,one_smul]
  linarith only [hb,hDiffJ,ham,hK,hCutJ]

end WP.V5.DenseSimple
