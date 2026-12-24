import Papers.WP.Proof.Spectral.RegularizedHeatSource.CompactWpHeatMeasurable
import Papers.WP.Proof.Spectral.RegularizedHeatSource.WpGaussianTail

/-! Removal of the smooth length cutoff in the native WP hyperbolic heat
statistic, with an expected Gaussian error and the original deterministic
compact geometric functionals as its defining limit. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.Stage1.RegularizedGeometric SimpleHeat
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB)

private def cutoffRadius (k : ℕ) : ℝ := (k : ℝ) + 2

private theorem cutoffRadius_ge (k : ℕ) : 2 ≤ cutoffRadius k := by
  unfold cutoffRadius
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

private theorem cutoffRadius_tendsto : Tendsto cutoffRadius atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨k,hk⟩ := exists_nat_ge b
  filter_upwards [eventually_ge_atTop k] with i hi
  have hh : (k : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  unfold cutoffRadius
  linarith

private theorem gaussian_decay (c : ℝ) (hc : 0 < c) :
    Tendsto (fun R : ℝ => Real.exp (-c * R^2)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_const_mul_pow_atTop (by norm_num) (neg_neg_of_pos hc))

/-- The full actual heat orbital series is Borel on each WP moduli space. -/
theorem actual_wp_full_heat_orbital_measurable (T : MulticurveTopology.{u,v,w,a} G H)
    (AC : AmbientCurveCompatibility A T) {g n : ℕ} (z : ℂ) (hz : 0 < z.re) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => actualWpFullHeatOrbital W X z) := by
  let Y (k : ℕ) (X : G.Moduli g n (fun _ => 0)) :=
    actualWpCompactHeatOrbital W X (cutoffRadius k) (cutoffRadius_ge k) z
  refine measurable_of_tendsto_metrizable (f:=Y)
    (fun k => actual_wp_compact_heat_orbital_measurable W T AC (cutoffRadius k) (cutoffRadius_ge k) z) ?_
  apply tendsto_pi_nhds.mpr
  intro X
  obtain ⟨C,c,hC,hc',h⟩ := actual_wp_heat_orbital_gaussian_tail W {z} isCompact_singleton
    (by intro w hw; simpa only [mem_singleton_iff.mp hw] using hz)
  have hb := ((gaussian_decay c hc').comp cutoffRadius_tendsto).const_mul
    (C*(2*Real.pi*(2*(g:ℝ)+(n:ℝ))))
  rw [mul_zero] at hb
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 hb ε hε
  refine ⟨N,fun j hj => ?_⟩
  have hh := h X (cutoffRadius j) (cutoffRadius_ge j) z (by simp)
  rw [dist_eq_norm, norm_sub_rev]
  have hnonneg : 0 ≤ (C * (2 * Real.pi * (2 * (g : ℝ) + (n : ℝ)))) *
      Real.exp (-c * cutoffRadius j ^ 2) := by positivity
  exact hh.trans_lt (by
    simpa only [dist_zero_right,Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg hnonneg] using hN j hj)

/-- Original complex deterministic geometric functional with its smooth
length cutoff, formed from both real compact source functionals. -/
def wpHeatCutoffValue (M : HuangBorderedModuliFamily.{u,v,w} G) (θ R : ℝ) (z : ℂ) : ℂ :=
  if hR : 2 ≤ R then
    (geometricFunctional M θ (heatCutoffTestRe R hR z) (R+1) : ℂ) +
      (geometricFunctional M θ (heatCutoffTestIm R hR z) (R+1) : ℂ)*Complex.I
  else 0

theorem integral_dist_bound {Ω : Type*} [MeasurableSpace Ω] (p : Measure Ω)
    [IsProbabilityMeasure p] {Y Z : Ω → ℂ} (hY : Integrable Y p) (hZ : Integrable Z p)
    (a b : ℂ) (d : ℝ) (h : ∀ X, ‖Y X - Z X‖ ≤ d) :
    ‖a - b‖ ≤ (∫ X, ‖Y X - a‖ ∂p) + (∫ X, ‖Z X - b‖ ∂p) + d := by
  have h₁ : Integrable (fun X => ‖Y X - a‖) p := (hY.sub (integrable_const a)).norm
  have h₂ : Integrable (fun X => ‖Z X - b‖) p := (hZ.sub (integrable_const b)).norm
  have h₁₂ : Integrable (fun X => ‖Y X-a‖+‖Z X-b‖) p := h₁.add h₂
  have hp := integral_mono (integrable_const ‖a-b‖) (h₁₂.add (integrable_const d))
    (fun X => by
      change ‖a-b‖ ≤ ‖Y X-a‖+‖Z X-b‖+d
      calc
        ‖a-b‖ ≤ ‖a-Y X‖+‖Y X-b‖ := by simpa only [dist_eq_norm] using dist_triangle a (Y X) b
        _ ≤ ‖a-Y X‖+(‖Y X-Z X‖+‖Z X-b‖) := by gcongr; simpa only [dist_eq_norm] using dist_triangle (Y X) (Z X) b
        _ ≤ _ := by rw [norm_sub_rev a (Y X)]; linarith [h X])
  dsimp only [Pi.add_apply] at hp
  rw [integral_add h₁₂ (integrable_const d),integral_add h₁ h₂] at hp
  simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using hp

private theorem integral_cutoff_bound {Ω : Type*} [MeasurableSpace Ω] (p : Measure Ω)
    [IsProbabilityMeasure p] {Y Z : Ω → ℂ} (hY : Integrable Y p) (hZ : Integrable Z p)
    (a b : ℂ) (d : ℝ) (h : ∀ X, ‖Y X - Z X‖ ≤ d) :
    (∫ X, ‖Y X - a‖ ∂p) ≤ (∫ X, ‖Z X - b‖ ∂p) + (d+‖a-b‖) := by
  have hF : Integrable (fun X => ‖Y X - a‖) p := (hY.sub (integrable_const a)).norm
  have hG : Integrable (fun X => ‖Z X - b‖) p := (hZ.sub (integrable_const b)).norm
  have hp := integral_mono hF (hG.add (integrable_const (d+‖a-b‖))) (fun X => by
    change ‖Y X-a‖ ≤ ‖Z X-b‖+(d+‖a-b‖)
    calc
      ‖Y X-a‖ ≤ ‖Y X-Z X‖+‖Z X-a‖ := by simpa only [dist_eq_norm] using dist_triangle (Y X) (Z X) a
      _ ≤ ‖Y X-Z X‖+(‖Z X-b‖+‖b-a‖) := by gcongr; simpa only [dist_eq_norm] using dist_triangle (Z X) b a
      _ ≤ _ := by rw [norm_sub_rev b a]; linarith [h X])
  dsimp only [Pi.add_apply] at hp
  rw [integral_add hG (integrable_const (d+‖a-b‖))] at hp
  simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using hp

/-- Removing the cutoff in (V.10) on the actual fixed WP surfaces. The
limit is the all-real-cutoffs limit of the source compact functionals. -/
theorem actual_wp_full_heat_orbital_L1
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (z : ℂ) (hz : 0 < z.re) :
    ∃ limit : ℂ, Tendsto (fun R : ℝ => wpHeatCutoffValue M θ R z) atTop (𝓝 limit) ∧
      (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        actualWpFullHeatOrbital W X z / (ns i : ℂ)) (wpProbability G (gs i) (ns i))) ∧
      Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        ‖actualWpFullHeatOrbital W X z / (ns i : ℂ) - limit‖ ∂wpProbability G (gs i) (ns i))
        atTop (𝓝 0) := by
  let Ω (i : ℕ) := G.Moduli (gs i) (ns i) (fun _ => 0)
  let p (i : ℕ) := wpProbability G (gs i) (ns i)
  let F (i : ℕ) (X : Ω i) := actualWpFullHeatOrbital W X z / (ns i : ℂ)
  let K (R : ℝ) (hR : 2 ≤ R) (i : ℕ) (X : Ω i) :=
    actualWpCompactHeatOrbital W X R hR z / (ns i : ℂ)
  let L (R : ℝ) := wpHeatCutoffValue M θ R z
  have hK (R : ℝ) (hR : 2 ≤ R) : (∀ᶠ i in atTop, Integrable (K R hR i) (p i)) ∧
      Tendsto (fun i => ∫ X, ‖K R hR i X - L R‖ ∂p i) atTop (𝓝 0) := by
    dsimp [K,L,p]
    rw [wpHeatCutoffValue,dite_eq_left hR]
    exact actual_wp_compact_heat_orbital_L1 W T MI AC S M N gs ns hn θ hθ hRate R hR z
  obtain ⟨C,c,hC,hc',h0⟩ := actual_wp_normalized_heat_orbital_gaussian_tail W {z}
    isCompact_singleton (by intro w hw; simpa only [mem_singleton_iff.mp hw] using hz)
    (θ+1) (by positivity)
  let tail (R : ℝ) := C*Real.exp (-c*R^2)
  have ht : Tendsto tail atTop (𝓝 0) := by
    simpa only [tail,mul_zero] using (gaussian_decay c hc').const_mul C
  have hn' := hn.eventually_ge_atTop 3
  have hRate' := hRate.eventually_le_const (show θ < θ+1 by linarith)
  have htail : ∀ᶠ i in atTop, ∀ (R : ℝ) (hR : 2 ≤ R) (X : Ω i), ‖F i X-K R hR i X‖ ≤ tail R := by
    filter_upwards [hRate'] with i hi R hR X
    exact h0 hi X R hR z (by simp)
  have hp (i : ℕ) (hi : 3 ≤ ns i) : IsProbabilityMeasure (p i) :=
    positive_cusps_probability G _ _ (by unfold WP.Stable; omega) (by omega)
  have hFI : ∀ᶠ i in atTop, Integrable (F i) (p i) := by
    have hR : (2 : ℝ) ≤ 2 := le_rfl
    filter_upwards [hn',htail,(hK 2 hR).1] with i hni hi hKI
    let _ := hp i hni
    have hm := (actual_wp_full_heat_orbital_measurable W T AC (g:=gs i) (n:=ns i) z hz).div_const (ns i : ℂ)
    apply (hKI.norm.add (integrable_const (tail 2))).mono' hm.aestronglyMeasurable
    exact ae_of_all _ (fun X => by
      change ‖F i X‖ ≤ ‖K 2 hR i X‖+tail 2
      have hh := dist_triangle (F i X) (K 2 hR i X) 0
      rw [dist_zero_right,dist_eq_norm (F i X) (K 2 hR i X),dist_zero_right] at hh
      linarith [hi 2 hR X])
  have hdist (R Q : ℝ) (hR : 2 ≤ R) (hQ : 2 ≤ Q) : ‖L R-L Q‖ ≤ tail R+tail Q := by
    have htend := ((hK R hR).2.add (hK Q hQ).2).add_const (tail R+tail Q)
    rw [zero_add,zero_add] at htend
    apply ge_of_tendsto htend
    filter_upwards [hn',htail,(hK R hR).1,(hK Q hQ).1] with i hni hi hRI hQI
    let _ := hp i hni
    apply integral_dist_bound (p i) hRI hQI _ _ _
    intro X
    calc
      ‖K R hR i X-K Q hQ i X‖ ≤ ‖K R hR i X-F i X‖+‖F i X-K Q hQ i X‖ := by simpa only [dist_eq_norm] using dist_triangle (K R hR i X) (F i X) (K Q hQ i X)
      _ ≤ tail R+tail Q := by rw [norm_sub_rev (K R hR i X) (F i X)]; exact add_le_add (hi R hR X) (hi Q hQ X)
  have hseq : CauchySeq (fun k => L (cutoffRadius k)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨q,hq⟩ := eventually_atTop.1
      ((ht.comp cutoffRadius_tendsto).eventually_lt_const (show 0 < ε/2 by positivity))
    refine ⟨q,fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hqm : tail (cutoffRadius m) < ε/2 := hq m hm
    have hqn : tail (cutoffRadius n) < ε/2 := hq n hn
    exact (hdist _ _ (cutoffRadius_ge m) (cutoffRadius_ge n)).trans_lt (by linarith)
  obtain ⟨limit,hlimit⟩ := cauchySeq_tendsto_of_complete hseq
  have hErr (R : ℝ) (hR : 2 ≤ R) : ‖L R-limit‖ ≤ tail R := by
    have ht' : Tendsto (fun k => ‖L R-L (cutoffRadius k)‖) atTop (𝓝 ‖L R-limit‖) :=
      (tendsto_const_nhds.sub hlimit).norm
    have ht'' : Tendsto (fun k => tail R+tail (cutoffRadius k)) atTop (𝓝 (tail R)) := by
      simpa only [Function.comp_def,add_zero] using
        (tendsto_const_nhds (x:=tail R)).add (ht.comp cutoffRadius_tendsto)
    apply le_of_tendsto_of_tendsto' ht' ht''
    intro k
    exact hdist R _ hR (cutoffRadius_ge k)
  refine ⟨limit,?_,hFI,?_⟩
  · apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [eventually_ge_atTop (2:ℝ),ht.eventually_lt_const hε] with R hR hlt
    rw [dist_eq_norm]
    exact (hErr R hR).trans_lt hlt
  · apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨R,hR,htR⟩ : ∃ R : ℝ, 2 ≤ R ∧ tail R < ε/3 :=
      ((eventually_ge_atTop (2:ℝ)).and (ht.eventually_lt_const (show 0 < ε/3 by positivity))).exists
    filter_upwards [hn',hFI,htail,(hK R hR).1,(hK R hR).2.eventually_lt_const
      (show 0 < ε/3 by positivity)] with i hni hiF hiT hiR hiL
    let _ := hp i hni
    have hi := integral_cutoff_bound (p i) hiF hiR limit (L R) (tail R) (hiT R hR)
    rw [norm_sub_rev limit (L R)] at hi
    have hnn : 0 ≤ ∫ X, ‖F i X-limit‖ ∂p i := integral_nonneg (fun _ => norm_nonneg _)
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hnn]
    linarith [hErr R hR]

end WP.V5.Stage1.RegularizedHeat
