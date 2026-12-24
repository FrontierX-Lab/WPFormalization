import Papers.WP.Proof.Analysis.Painleve.CCH.PositiveLongZeroEnergyPrimitive
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace WP.Analysis.PainleveLongPartial
open Complex Set Filter Metric MeasureTheory
open WP.Analysis.PainleveNativeElliptic WP.Analysis.PainleveNativeLowerContour
open WP.Analysis.PainleveNativeExpandedLower WP.Analysis.PainleveNativeNote9Graph
open WP.Analysis.PainleveNativeContourVariation WP.Analysis.PainleveNote9FullDomain
open WP.Analysis.PainleveOriginalContour
open scoped Topology

abbrev SmallEnergy := {s : ℂ // ‖s‖ < (1 / 6 : ℝ)}
def zeroEnergy : SmallEnergy := ⟨0, by norm_num⟩

lemma expandedRatio_real_pos_small (s : SmallEnergy) (p : ℝ) :
    0 < (expandedRatio s.1 1 p).re := by
  have hn : ‖s.1 / nativeCubic (expandedArc 1 p) 0‖ < 1 / 2 := by
    rw [norm_div]
    apply (div_lt_iff₀ (lt_of_lt_of_le (by norm_num) (expanded_cubic_norm_lower 1 p))).mpr
    nlinarith [s.property, expanded_cubic_norm_lower 1 p]
  have he : expandedRatio s.1 1 p = 1 + s.1 / nativeCubic (expandedArc 1 p) 0 := by
    unfold expandedRatio
    have hh : nativeCubic (expandedArc 1 p) s.1 = nativeCubic (expandedArc 1 p) 0 + s.1 := by
      unfold nativeCubic
      ring
    rw [hh, add_div, div_self (expanded_cubic_ne_zero 1 p)]
  have hr := (abs_le.mp (Complex.abs_re_le_norm (s.1 / nativeCubic (expandedArc 1 p) 0))).1
  rw [he]
  simp only [Complex.add_re, Complex.one_re]
  linarith

lemma expandedAuxRoot_continuous_reverse : Continuous (fun p : ℝ => expandedAuxRoot 1 (1 - p)) := by
  have hr : Continuous (fun p : ℝ => sqrt (expandedAuxRadicand 1 (1 - p))) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hc : ContinuousAt (fun q : ℝ => expandedAuxRadicand 1 (1 - q)) p := by
      unfold expandedAuxRadicand
      fun_prop
    exact ContinuousAt.comp (f := fun q : ℝ => expandedAuxRadicand 1 (1 - q)) (g := sqrt)
      (Complex.continuousAt_sqrt (Or.inl (expandedAuxRadicand_real_pos 1 (1 - p)).le)) hc
  have he : Continuous (fun p : ℝ => exp (-((Real.pi : ℂ) * I) * ((1 - p : ℝ) : ℂ) / 2)) := by
    fun_prop
  exact he.mul hr

lemma prefixU_continuous (i : Fin 4) : Continuous (prefixU i) :=
  continuous_iff_continuousAt.mpr fun p => (prefixU_hasDerivAt i p).continuousAt

/-- A continuous extension on the actual small-energy subtype; equality to the actual
root is proved below only on its genuine upper-domain paths. -/
def rootExtension (i : Fin 4) (s : SmallEnergy) (p : ℝ) : ℂ :=
  if i = 1 then -expandedArcRoot s.1 1 (1 - p)
  else lowerUpperSqrtFormula (nativeCubic (prefixU i p) s.1)

lemma rootExtension_continuous (i : Fin 4) :
    Continuous (fun v : SmallEnergy × ℝ => rootExtension i v.1 v.2) := by
  by_cases hi : i = 1
  · subst i
    have hu : Continuous (fun v : SmallEnergy × ℝ => expandedArc 1 (1 - v.2)) := by
      unfold expandedArc lowerArcPhase
      fun_prop
    have hv : Continuous (fun v : SmallEnergy × ℝ => expandedAuxRoot 1 (1 - v.2)) :=
      expandedAuxRoot_continuous_reverse.comp continuous_snd
    have hratio : Continuous (fun v : SmallEnergy × ℝ => expandedRatio v.1.1 1 (1 - v.2)) := by
      unfold expandedRatio nativeCubic
      simp only [add_zero]
      exact ((((hu.pow 3).div_const 3).add (hu.pow 2)).add
        (continuous_subtype_val.comp continuous_fst)).div
        (((hu.pow 3).div_const 3).add (hu.pow 2))
        (fun v => by simpa only [nativeCubic, add_zero] using
          expanded_cubic_ne_zero 1 (1 - v.2))
    have hs : Continuous (fun v : SmallEnergy × ℝ =>
        sqrt (expandedRatio v.1.1 1 (1 - v.2))) := by
      apply continuous_iff_continuousAt.mpr
      intro v
      exact ContinuousAt.comp
        (f := fun v : SmallEnergy × ℝ => expandedRatio v.1.1 1 (1 - v.2)) (g := sqrt)
        (Complex.continuousAt_sqrt
          (Or.inl (expandedRatio_real_pos_small v.1 (1 - v.2)).le)) hratio.continuousAt
    have hreference := ((hu.neg.mul hv).div_const (Real.sqrt 3 : ℂ)).mul hs
    convert hreference.neg using 1
    funext v
    rfl
  · have hu : Continuous (fun v : SmallEnergy × ℝ => prefixU i v.2) :=
      (prefixU_continuous i).comp continuous_snd
    have hP : Continuous (fun v : SmallEnergy × ℝ => nativeCubic (prefixU i v.2) v.1.1) := by
      unfold nativeCubic
      exact (((hu.pow 3).div_const 3).add (hu.pow 2)).add
        (continuous_subtype_val.comp continuous_fst)
    simpa only [rootExtension, ite_eq_right hi, Function.comp_def] using
      lowerUpperSqrtFormula_continuous.comp hP

lemma prefix_graph_cubic_im_nonneg (i : Fin 4) (hi : i ≠ 1) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) : 0 ≤ (nativeCubic (prefixU i p) 0).im := by
  have hrev : 1 - p ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  fin_cases i
  · exact note9Point_cubic_im_nonneg 0 1 hrev
  · exact (hi rfl).elim
  · exact note9Point_cubic_im_nonneg 5 1 hrev
  · exact note9Point_cubic_im_nonneg 4 1 hrev

lemma rootExtension_eq_actual (i : Fin 4) (s : SmallEnergy) (hs : 0 ≤ s.1.im)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : rootExtension i s p = prefixR i s.1 p := by
  by_cases hi : i = 1
  · subst i
    rfl
  · have hP : 0 ≤ (nativeCubic (prefixU i p) s.1).im := by
      have he : nativeCubic (prefixU i p) s.1 = nativeCubic (prefixU i p) 0 + s.1 := by
        unfold nativeCubic
        ring
      rw [he, Complex.add_im]
      exact add_nonneg (prefix_graph_cubic_im_nonneg i hi hp) hs
    rw [rootExtension, ite_eq_right hi, ← lowerSqrt_eq_upperFormula hP]
    fin_cases i
    · exact (prefixR_zero s.1 p).symm
    · exact (hi rfl).elim
    · exact (prefixR_two s.1 p).symm
    · exact (prefixR_three s.1 p).symm

def formExtension (i : Fin 4) (s : SmallEnergy) (p : ℝ) : ℂ :=
  rootExtension i s p * prefixVelocity i p

lemma formExtension_continuous (i : Fin 4) :
    Continuous (fun v : SmallEnergy × ℝ => formExtension i v.1 v.2) :=
  (rootExtension_continuous i).mul ((prefixVelocity_continuous i).comp continuous_snd)

def partialExtension (s : SmallEnergy) (p : ℝ) : ℂ :=
  (∫ t : ℝ in (0 : ℝ)..1, formExtension 0 s t) +
  (∫ t : ℝ in (0 : ℝ)..1, formExtension 1 s t) +
  (∫ t : ℝ in (0 : ℝ)..1, formExtension 2 s t) +
  (∫ t : ℝ in (0 : ℝ)..p, formExtension 3 s t)

lemma partialExtension_continuous :
    Continuous (fun v : SmallEnergy × ℝ => partialExtension v.1 v.2) := by
  have hc (i : Fin 4) : Continuous (fun s : SmallEnergy =>
      ∫ t : ℝ in (0 : ℝ)..1, formExtension i s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (formExtension_continuous i) 0 1
  have hp : Continuous (fun v : SmallEnergy × ℝ =>
      ∫ t : ℝ in (0 : ℝ)..v.2, formExtension 3 v.1 t) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (formExtension_continuous 3)
  exact (((hc 0 |>.comp continuous_fst).add (hc 1 |>.comp continuous_fst)).add
    (hc 2 |>.comp continuous_fst)).add hp

lemma partialExtension_eq_actual (s : SmallEnergy) (hs : 0 ≤ s.1.im)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    partialExtension s p = positiveLongPartial false s.1 3 p := by
  have hi (i : Fin 4) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
      (∫ t : ℝ in (0 : ℝ)..a, formExtension i s t) =
        ∫ t : ℝ in (0 : ℝ)..a, prefixR i s.1 t * prefixVelocity i t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le ha.1] at ht
    exact congrArg (fun z : ℂ => z * prefixVelocity i t)
      (rootExtension_eq_actual i s hs ⟨ht.1, ht.2.trans ha.2⟩)
  rw [partialExtension, positiveLongPartial_critical_sum,
    hi 0 (by norm_num), hi 1 (by norm_num), hi 2 (by norm_num), hi 3 hp]


/-- Used only to transport a neighborhood of zero to its honest small-energy subtype. -/
def smallEnergyLift (s : ℂ) : SmallEnergy :=
  if h : ‖s‖ < (1 / 6 : ℝ) then ⟨s, h⟩ else zeroEnergy

lemma smallEnergyLift_value {s : ℂ} (hs : ‖s‖ < (1 / 6 : ℝ)) :
    (smallEnergyLift s).val = s := by
  rw [smallEnergyLift, dite_eq_left hs]

lemma smallEnergyLift_tendsto_zero : Tendsto smallEnergyLift (𝓝 (0 : ℂ)) (𝓝 zeroEnergy) := by
  apply tendsto_subtype_rng.mpr
  have hnorm : Tendsto (fun s : ℂ => ‖s‖) (𝓝 0) (𝓝 (0 : ℝ)) := by
    simpa using (continuous_norm.tendsto (0 : ℂ))
  have hh : ∀ᶠ s : ℂ in 𝓝 0, ‖s‖ < (1 / 6 : ℝ) :=
    hnorm.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 6)
  exact tendsto_id.congr' (hh.mono fun s hs => (smallEnergyLift_value hs).symm)

def partialUpperDomain : Set (ℂ × ℝ) :=
  {v | v.1 ∈ note9FullDomain ∧ v.2 ∈ Icc (0 : ℝ) 1}

/-- The actual long partial is jointly continuous at zero energy along its true upper domain. -/
theorem positiveLongPartial_zero_joint {p₀ : ℝ} (hp₀ : p₀ ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun v : ℂ × ℝ => positiveLongPartial false v.1 3 v.2)
      (𝓝[partialUpperDomain] ((0 : ℂ), p₀))
      (𝓝 (positiveLongPartial false 0 3 p₀)) := by
  have hσ : Tendsto (fun v : ℂ × ℝ => (smallEnergyLift v.1, v.2))
      (𝓝 ((0 : ℂ), p₀)) (𝓝 (zeroEnergy, p₀)) :=
    by
      rw [nhds_prod_eq]
      simpa only [Function.comp_apply] using
        (smallEnergyLift_tendsto_zero.comp tendsto_fst).prodMk_nhds tendsto_snd
  have hh := partialExtension_continuous.continuousAt.tendsto.comp hσ
  have h0 : partialExtension zeroEnergy p₀ = positiveLongPartial false 0 3 p₀ :=
    partialExtension_eq_actual zeroEnergy (by norm_num [zeroEnergy]) hp₀
  change Tendsto _ _ (𝓝 (partialExtension zeroEnergy p₀)) at hh
  rw [h0] at hh
  apply (hh.mono_left nhdsWithin_le_nhds).congr'
  have hnorm : Tendsto (fun v : ℂ × ℝ => ‖v.1‖) (𝓝 ((0 : ℂ), p₀))
      (𝓝 (0 : ℝ)) := by
    simpa using (continuous_fst.norm.tendsto ((0 : ℂ), p₀))
  have hn : ∀ᶠ v : ℂ × ℝ in 𝓝 ((0 : ℂ), p₀), ‖v.1‖ < (1 / 6 : ℝ) :=
    hnorm.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 6)
  filter_upwards [self_mem_nhdsWithin, hn.filter_mono nhdsWithin_le_nhds] with v hv hnv
  have hs : (smallEnergyLift v.1).val = v.1 := smallEnergyLift_value hnv
  have hi : 0 ≤ (smallEnergyLift v.1).val.im := by rw [hs]; exact hv.1.1.le
  simpa only [Function.comp_apply, hs] using
    partialExtension_eq_actual (smallEnergyLift v.1) hi hv.2

/-- The same original long partial really tends to its computed critical value. -/
theorem positiveLongPartial_critical_zero_limit :
    Tendsto (fun s : ℂ => positiveLongPartial false s 3 (1 / 4))
      (𝓝[note9FullDomain] (0 : ℂ)) (𝓝 ((-12 + 4 * (Real.sqrt 3 : ℂ) * I) / 5)) := by
  have hp : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hpair : Tendsto (fun s : ℂ => (s, (1 / 4 : ℝ))) (𝓝[note9FullDomain] (0 : ℂ))
      (𝓝[partialUpperDomain] ((0 : ℂ), (1 / 4 : ℝ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨hs, hp⟩
  have hh := (positiveLongPartial_zero_joint hp).comp hpair
  rw [positiveLongPartial_zero_critical] at hh
  exact hh

end WP.Analysis.PainleveLongPartial
