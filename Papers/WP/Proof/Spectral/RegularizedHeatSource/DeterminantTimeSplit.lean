import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantLimitIntegral
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantTimeWindow
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The original orbital normalization split into the two endpoint tails
and one positive compact interval. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w
namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral
open scoped _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (M : HuangBorderedModuliFamily.{u,v,w} G)

private theorem orbitalIntegral_Ioc_split {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hI : IntegrableOn f (Ioc a c)) :
    (∫ t in Ioc a c, f t) = (∫ t in Ioc a b, f t) + ∫ t in Ioc b c, f t := by
  have hDisj : Disjoint (Ioc a b) (Ioc b c) := Set.disjoint_left.mpr (fun t h₁ h₂ => h₂.1.not_ge h₁.2)
  simpa only [Ioc_union_Ioc_eq_Ioc hab hbc] using
    (setIntegral_union hDisj measurableSet_Ioc
      (hI.mono_set (fun _ ht => ⟨ht.1,ht.2.trans hbc⟩))
      (hI.mono_set (fun _ ht => ⟨hab.trans_lt ht.1,ht.2⟩)))

private theorem orbitalIntegral_Ioi_split {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hI : IntegrableOn f (Ioi a)) :
    (∫ t in Ioi a, f t) = (∫ t in Ioc a b, f t) + ∫ t in Ioi b, f t := by
  have hDisj : Disjoint (Ioc a b) (Ioi b) := Set.disjoint_left.mpr (fun t h₁ h₂ => h₂.not_ge h₁.2)
  simpa only [Ioc_union_Ioi_eq_Ioi hab] using (setIntegral_union hDisj measurableSet_Ioi
    (hI.mono_set Ioc_subset_Ioi_self) (hI.mono_set (Ioi_subset_Ioi hab)))

/-- Pathwise comparison for the original normalized statistic. The
subtracted constant is supported on the actual part above time one. -/
theorem actual_wp_orbital_integral_error_bound {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (hn : 0 < n) (θ ε T : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hT : 2 ≤ T)
    (hcθ : ContinuousOn (wpOrbitalHeatLimit M θ) (Ioi 0))
    (hpθ : ∀ t : ℝ, 0 < t → 0 ≤ wpOrbitalHeatLimit M θ t)
    (hIθ : IntegrableOn (fun t => wpOrbitalHeatLimit M θ t/t) (Ioi 0))
    (hLo : IntegrableOn (fun t : ℝ => (actualWpFullHeatOrbital W X (t:ℂ)).re/((n:ℝ)*t)) (Ioc 0 1))
    (hHi : IntegrableOn (fun t : ℝ => ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/((n:ℝ)*t)) (Ioi T)) :
    |actualWpOrbitalHeatIntegral W X/(n:ℝ)-wpOrbitalHeatLimitIntegral M θ| ≤
      (∫ t in Ioc (0:ℝ) ε, (actualWpFullHeatOrbital W X (t:ℂ)).re/((n:ℝ)*t)) +
      (∫ t in Ioc (0:ℝ) ε, wpOrbitalHeatLimit M θ t/t) +
      (∫ t in Icc ε T, |(actualWpFullHeatOrbital W X (t:ℂ)).re/(n:ℝ)-wpOrbitalHeatLimit M θ t|/t) +
      (∫ t in Ioi T, ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/((n:ℝ)*t)) +
      (∫ t in Ioi T, wpOrbitalHeatLimit M θ t/t) +
      (∫ t in Ioc (1:ℝ) T, 1/t)/(n:ℝ) := by
  let b (t : ℝ) := (actualWpFullHeatOrbital W X (t:ℂ)).re
  let f (t : ℝ) := b t/((n:ℝ)*t)
  let q (t : ℝ) := (b t-1)/((n:ℝ)*t)
  let c (t : ℝ) := 1/((n:ℝ)*t)
  let m (t : ℝ) := wpOrbitalHeatLimit M θ t/t
  let qAbs (t : ℝ) := ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/((n:ℝ)*t)
  let d (t : ℝ) := |b t/(n:ℝ)-wpOrbitalHeatLimit M θ t|/t
  have hcB : ContinuousOn b (Ioi 0) :=
    Complex.continuous_re.comp_continuousOn (actual_wp_orbital_heat_time_continuousOn W X)
  have hcDen : Continuous (fun t : ℝ => (n:ℝ)*t) := by fun_prop
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hfC : ContinuousOn f (Ioi 0) :=
    hcB.div hcDen.continuousOn (fun t ht => (mul_pos hnR (show 0 < t from ht)).ne')
  have hcC : ContinuousOn c (Ioi 0) :=
    continuousOn_const.div hcDen.continuousOn (fun t ht => (mul_pos hnR (show 0 < t from ht)).ne')
  have hqEq : q = f - c := by
    funext t
    simp only [Pi.sub_apply,f,q,c,sub_div]
  have hqC : ContinuousOn q (Ioi 0) := hqEq ▸ hfC.sub hcC
  have hdC : ContinuousOn d (Ioi 0) :=
    (((hcB.div_const _).sub hcθ).abs).div continuousOn_id (fun t ht => (show 0 < t from ht).ne')
  have hFmid : IntegrableOn f (Icc ε T) :=
    (hfC.mono (fun _ ht => hε.trans_le ht.1)).integrableOn_compact isCompact_Icc
  have hDmid : IntegrableOn d (Icc ε T) :=
    (hdC.mono (fun _ ht => hε.trans_le ht.1)).integrableOn_compact isCompact_Icc
  have hCmid : IntegrableOn c (Ioc 1 T) := ((hcC.mono
    (show Icc (1:ℝ) T ⊆ Ioi 0 from fun _ ht => zero_lt_one.trans_le ht.1)).integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hFmidOne : IntegrableOn f (Ioc 1 T) :=
    hFmid.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hε₁))
  have hQmid : IntegrableOn q (Ioc 1 T) := hqEq ▸ hFmidOne.sub hCmid
  have hAeHi : ∀ᵐ t : ℝ ∂(volume : Measure ℝ).restrict (Ioi T), t ∈ Ioi T :=
    ae_restrict_mem measurableSet_Ioi
  have hQbound : ∀ᵐ t : ℝ ∂(volume : Measure ℝ).restrict (Ioi T), ‖q t‖ ≤ qAbs t := by
    filter_upwards [hAeHi] with t ht
    have ht₀ : 0 < t := (show 0 < T by linarith).trans ht
    have hnneg : 0 ≤ (n:ℝ)*t := mul_nonneg (Nat.cast_nonneg _) ht₀.le
    rw [show ‖q t‖ = |b t-1|/((n:ℝ)*t) by
      simp only [q,Real.norm_eq_abs,abs_div,abs_of_nonneg hnneg]]
    apply div_le_div_of_nonneg_right _ hnneg
    simpa only [b,Complex.sub_re,Complex.one_re] using
      Complex.abs_re_le_norm (actualWpFullHeatOrbital W X (t:ℂ)-1)
  have hQhi : IntegrableOn q (Ioi T) :=
    hHi.mono' ((hqC.mono (fun _ ht => (show 0 < T by linarith).trans ht)).aestronglyMeasurable
      measurableSet_Ioi) hQbound
  have hT₁ : (1:ℝ) ≤ T := by linarith
  have hεT := hε₁.trans hT₁
  have hQall : IntegrableOn q (Ioi 1) := by
    rw [←Ioc_union_Ioi_eq_Ioi hT₁]
    exact hQmid.union hQhi
  have hLeft : (∫ t in Ioo (0:ℝ) 1, b t/t)/(n:ℝ) = ∫ t in Ioc (0:ℝ) 1, f t := by
    rw [←integral_div,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    apply integral_congr_ae
    exact ae_of_all _ (fun t => by
      change b t/t/(n:ℝ) = b t/((n:ℝ)*t)
      simp only [div_div,mul_comm])
  have hRight : (∫ t in Ioi (1:ℝ), (b t-1)/t)/(n:ℝ) = ∫ t in Ioi (1:ℝ), q t := by
    rw [←integral_div]
    apply integral_congr_ae
    exact ae_of_all _ (fun t => by
      change (b t-1)/t/(n:ℝ) = (b t-1)/((n:ℝ)*t)
      simp only [div_div,mul_comm])
  have hCorrection : (∫ t in Ioc (1:ℝ) T, c t) = (∫ t in Ioc (1:ℝ) T, 1/t)/(n:ℝ) := by
    rw [←integral_div]
    apply integral_congr_ae
    exact ae_of_all _ (fun t => by
      change 1/((n:ℝ)*t) = (1:ℝ)/t/(n:ℝ)
      simp only [div_div,mul_comm])
  have hJM :
      actualWpOrbitalHeatIntegral W X/(n:ℝ)-wpOrbitalHeatLimitIntegral M θ =
        ((∫ t in Ioc (0:ℝ) ε, f t)-(∫ t in Ioc (0:ℝ) ε, m t)) +
        ((∫ t in Ioc ε T, f t)-(∫ t in Ioc ε T, m t)) +
        ((∫ t in Ioi T, q t)-(∫ t in Ioi T, m t)) -
        (∫ t in Ioc (1:ℝ) T, c t) := by
    change ((∫ t in Ioo (0:ℝ) 1, b t/t)+(∫ t in Ioi (1:ℝ), (b t-1)/t))/(n:ℝ) -
      (∫ t in Ioi (0:ℝ), m t) = _
    rw [add_div,hLeft,hRight,orbitalIntegral_Ioc_split hε.le hε₁ hLo,
      orbitalIntegral_Ioi_split hT₁ hQall,orbitalIntegral_Ioi_split (hε.le.trans hεT) hIθ]
    rw [orbitalIntegral_Ioc_split hε.le hεT (hIθ.mono_set Ioc_subset_Ioi_self),
      orbitalIntegral_Ioc_split hε₁ hT₁ (hFmid.mono_set Ioc_subset_Icc_self)]
    have hQ : (∫ t in Ioc (1:ℝ) T, q t) =
        (∫ t in Ioc (1:ℝ) T, f t)-(∫ t in Ioc (1:ℝ) T, c t) := by
      rw [hqEq]
      exact integral_sub hFmidOne hCmid
    rw [hQ]
    ring
  have hFLo : 0 ≤ ∫ t in Ioc (0:ℝ) ε, f t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioc] with t ht
    exact div_nonneg (actual_wp_full_heat_orbital_real_nonnegative W X t ht.1).2
      (mul_nonneg (Nat.cast_nonneg _) ht.1.le)
  have hM_non {s : Set ℝ} (hs : MeasurableSet s) (hs' : s ⊆ Ioi 0) : 0 ≤ ∫ t in s, m t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) hs] with t ht
    have ht' : 0 < t := hs' ht
    exact div_nonneg (hpθ t ht') ht'.le
  have hMLo := hM_non (s:=Ioc (0:ℝ) ε) measurableSet_Ioc Ioc_subset_Ioi_self
  have hMHi := hM_non (s:=Ioi T) measurableSet_Ioi (Ioi_subset_Ioi (show 0 ≤ T by linarith))
  have hCorrectNon : 0 ≤ ∫ t in Ioc (1:ℝ) T, c t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioc] with t ht
    exact one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans ht.1.le))
  have hQM : |∫ t in Ioi T, q t| ≤ ∫ t in Ioi T, qAbs t :=
    (abs_integral_le_integral_abs (f:=q)).trans (integral_mono_ae hQhi.abs hHi
      (hQbound.mono (fun t ht => by simpa only [Real.norm_eq_abs] using ht)))
  have hMid : |(∫ t in Ioc ε T, f t)-(∫ t in Ioc ε T, m t)| ≤ ∫ t in Icc ε T, d t := by
    rw [←integral_sub (hFmid.mono_set Ioc_subset_Icc_self)
      (hIθ.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hε.le)))]
    refine (abs_integral_le_integral_abs (f:=fun t => f t-m t)).trans ?_
    have hmEq : (∫ t in Ioc ε T, |f t-m t|) = ∫ t in Ioc ε T, d t := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioc] with t ht
      have ht' : 0 < t := hε.trans ht.1
      simp only [f,m,d,←div_div,←sub_div,abs_div,abs_of_pos ht']
    rw [hmEq]
    apply setIntegral_mono_set hDmid
    · exact (ae_restrict_mem measurableSet_Icc).mono
        (fun t ht => div_nonneg (abs_nonneg _) (hε.trans_le ht.1).le)
    · exact ae_of_all _ (fun _ ht => Ioc_subset_Icc_self ht)
  rw [hJM]
  have htriangle₁ := abs_add_le
    ((∫ t in Ioc (0:ℝ) ε, f t)-(∫ t in Ioc (0:ℝ) ε, m t))
    ((∫ t in Ioc ε T, f t)-(∫ t in Ioc ε T, m t))
  have htriangle₂ := abs_add_le
    (((∫ t in Ioc (0:ℝ) ε, f t)-(∫ t in Ioc (0:ℝ) ε, m t))+
      ((∫ t in Ioc ε T, f t)-(∫ t in Ioc ε T, m t)))
    ((∫ t in Ioi T, q t)-(∫ t in Ioi T, m t))
  have htriangle₃ := abs_sub
    (((∫ t in Ioc (0:ℝ) ε, f t)-(∫ t in Ioc (0:ℝ) ε, m t))+
      ((∫ t in Ioc ε T, f t)-(∫ t in Ioc ε T, m t))+
      ((∫ t in Ioi T, q t)-(∫ t in Ioi T, m t)))
    (∫ t in Ioc (1:ℝ) T, c t)
  have hLo' := abs_sub (∫ t in Ioc (0:ℝ) ε, f t) (∫ t in Ioc (0:ℝ) ε, m t)
  have hHi' := abs_sub (∫ t in Ioi T, q t) (∫ t in Ioi T, m t)
  rw [abs_of_nonneg hFLo,abs_of_nonneg hMLo] at hLo'
  rw [abs_of_nonneg hMHi] at hHi'
  rw [abs_of_nonneg hCorrectNon] at htriangle₃
  change _ ≤ (∫ t in Ioc (0:ℝ) ε, f t)+(∫ t in Ioc (0:ℝ) ε, m t)+(∫ t in Icc ε T, d t)+
    (∫ t in Ioi T, qAbs t)+(∫ t in Ioi T, m t)+(∫ t in Ioc (1:ℝ) T, 1/t)/(n:ℝ)
  rw [←hCorrection]
  linarith only [htriangle₁,htriangle₂,htriangle₃,hLo',hHi',hMid,hQM]

end WP.V5.Stage1.RegularizedHeat
