import Papers.WP.Proof.Analysis.Painleve.CCH.ActualOriginalInverseFlowBlock

/-! Actual real-clock membership follows from the exact curve and the calibrated endpoint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveClockDomain
open Complex Set Filter Metric MeasureTheory
open PainleveGlobalSlowFlow PainleveGlobalPeriods PainleveGlobalUnivalence
open PainleveUnboundedSchwarz PainleveSchwarzMiddle PainleveOriginalSchwarz PainleveCardano
open PainleveNote9FullDomain PainleveNativeElliptic
open WP.Topology.JordanDisk WP.Topology.PlanarJordanBridge
open scoped _root_.Topology

lemma preconnected_subset_schwarzImage {A : Set ℂ} (hA : IsPreconnected A)
    (hAC : A ⊆ originalSchwarzCurveᶜ) {x : ℂ} (hx : x ∈ A) (hxD : x ∈ schwarzImage) :
    A ⊆ schwarzImage := by
  let E := complexPlaneHomeomorph
  have hpre := hA.image E E.continuous.continuousOn
  have hoff : E '' A ⊆ (E '' originalSchwarzCurve)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨c, hc, he⟩
    have hcz : c = z := E.injective he
    exact hAC hz (hcz ▸ hc)
  have hcomp := hpre.subset_connectedComponentIn (mem_image_of_mem E hx) hoff
  change E x ∈ Schoenflies.inside (E '' originalSchwarzCurve) at hxD
  intro z hz
  exact Schoenflies.connectedComponentIn_subset_inside hxD (hcomp (mem_image_of_mem E hz))

def smallClockCone : Set ℂ := {z | 0 < z.re ∧ z.re < 1 / 4 ∧ |z.im| < z.re}

lemma smallClockCone_convex : Convex ℝ smallClockCone := by
  have h₁ : Convex ℝ {z : ℂ | 0 < z.re} := (convex_Ioi 0).linear_preimage Complex.reLm
  have h₂ : Convex ℝ {z : ℂ | z.re < 1 / 4} := (convex_Iio (1 / 4)).linear_preimage Complex.reLm
  have h₃ : Convex ℝ {z : ℂ | 0 < z.re - z.im} :=
    (convex_Ioi 0).linear_preimage (Complex.reLm - Complex.imLm)
  have h₄ : Convex ℝ {z : ℂ | 0 < z.re + z.im} :=
    (convex_Ioi 0).linear_preimage (Complex.reLm + Complex.imLm)
  convert h₁.inter (h₂.inter (h₃.inter h₄)) using 1
  ext z
  change (0 < z.re ∧ z.re < 1 / 4 ∧ |z.im| < z.re) ↔
    (0 < z.re ∧ z.re < 1 / 4 ∧ 0 < z.re - z.im ∧ 0 < z.re + z.im)
  rw [abs_lt]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, h1, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h0, h1, by linarith, by linarith⟩

lemma smallClockCone_off_curve : smallClockCone ⊆ originalSchwarzCurveᶜ := by
  intro z hz hc
  have ha := abs_lt.mp hz.2.2
  have hp : 0 < (z.re - z.im) * (z.re + z.im) := mul_pos (by linarith) (by linarith)
  have hq : 0 < z.re * (1 / 2 - z.re) := mul_pos hz.1 (by linarith [hz.2.1])
  rcases hc with hm | hm | hm | hm
  · have hn : normSq (z - (1 / 2 : ℂ)) = 1 / 4 := by
      rw [normSq_eq_norm_sq, hm.1]
      norm_num
    norm_num [normSq_apply, sub_re, sub_im] at hn
    nlinarith
  · have hn : normSq (z - 1) = 1 := by rw [normSq_eq_norm_sq, hm.1]; norm_num
    norm_num [normSq_apply, sub_re, sub_im] at hn
    nlinarith
  · linarith [hm.2.1, hz.2.1]
  · have hh := congrArg Complex.re hm
    rw [infinityValue_re] at hh
    linarith [hz.2.1]

lemma schwarz_imaginary_ray_normalized :
    Tendsto (fun y : ℝ => globalOriginalSchwarz ((y : ℂ) * I) / (y : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (5 * (Real.pi : ℂ) / 24)) := by
  have hp : Tendsto (fun y : ℝ => (y : ℂ) * I) (𝓝[>] (0 : ℝ))
      (𝓝[upperParameterDomain] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hh : Continuous (fun y : ℝ => (y : ℂ) * I) := by fun_prop
      have hh0 : Tendsto (fun y : ℝ => (y : ℂ) * I) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) :=
        by simpa only [ofReal_zero, zero_mul] using (hh.continuousAt (x := 0)).tendsto
      exact hh0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      change 0 < y at hy
      change 0 < ((y : ℂ) * I).im
      simpa only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, zero_mul, add_zero] using hy
  have hh := (globalOriginalSchwarz_zero_normalized_upper.comp hp).mul_const I
  have he : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ),
      (globalOriginalSchwarz ((y : ℂ) * I) / ((y : ℂ) * I)) * I =
        globalOriginalSchwarz ((y : ℂ) * I) / (y : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hn : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
    field_simp [hn, I_ne_zero]
  convert hh.congr' he using 1
  congr 1
  field_simp
  simp only [I_sq]
  ring

lemma exists_actual_image_in_smallClockCone :
    ∃ s : ℂ, s ∈ upperParameterDomain ∧ globalOriginalSchwarz s ∈ smallClockCone := by
  let c : ℝ := 5 * Real.pi / 24
  have hc : 0 < c := by dsimp [c]; positivity
  have hr : Tendsto (fun y : ℝ => globalOriginalSchwarz ((y : ℂ) * I) / (y : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (c : ℂ)) := by
    simpa only [c, ofReal_div, ofReal_mul, ofReal_ofNat] using schwarz_imaginary_ray_normalized
  have hz : Tendsto (fun y : ℝ => globalOriginalSchwarz ((y : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hh := hr.mul (Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    have he : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ),
        (globalOriginalSchwarz ((y : ℂ) * I) / (y : ℂ)) * (y : ℂ) =
          globalOriginalSchwarz ((y : ℂ) * I) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hy))
    simpa only [ofReal_zero, mul_zero] using hh.congr' he
  have hzRe : Tendsto (fun y : ℝ => (globalOriginalSchwarz ((y : ℂ) * I)).re)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    exact Complex.continuous_re.continuousAt.tendsto.comp hz
  have hcone : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ),
      0 < y ∧ globalOriginalSchwarz ((y : ℂ) * I) ∈ smallClockCone := by
    filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp hr (c / 4) (by positivity),
      hzRe.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with y hy he hsmall
    change 0 < y at hy
    rw [dist_eq_norm] at he
    have hR := (Complex.abs_re_le_norm _).trans_lt he
    have hI := (Complex.abs_im_le_norm _).trans_lt he
    simp only [sub_re, ofReal_re] at hR
    simp only [sub_im, ofReal_im, sub_zero] at hI
    have hpos : 0 < (globalOriginalSchwarz ((y : ℂ) * I) / (y : ℂ)).re := by
      linarith [(abs_le.mp hR.le).1]
    have hcon : |(globalOriginalSchwarz ((y : ℂ) * I) / (y : ℂ)).im| <
        (globalOriginalSchwarz ((y : ℂ) * I) / (y : ℂ)).re := by
      linarith [(abs_le.mp hR.le).1]
    rw [Complex.div_ofReal_re] at hpos
    rw [Complex.div_ofReal_im, Complex.div_ofReal_re, abs_div, abs_of_pos hy] at hcon
    exact ⟨hy, by simpa only [zero_mul] using (lt_div_iff₀ hy).mp hpos,
      hsmall, (div_lt_div_iff_of_pos_right hy).mp hcon⟩
  obtain ⟨y, hy, hh⟩ := hcone.exists
  refine ⟨(y : ℂ) * I, ?_, hh⟩
  change 0 < ((y : ℂ) * I).im
  simpa only [mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, zero_mul, add_zero] using hy

theorem smallClockCone_subset_image : smallClockCone ⊆ schwarzImage := by
  obtain ⟨s, hs, hc⟩ := exists_actual_image_in_smallClockCone
  exact preconnected_subset_schwarzImage smallClockCone_convex.isPreconnected
    smallClockCone_off_curve hc (schwarz_mem_image hs)

lemma real_clock_off_curve {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t : ℂ) ∉ originalSchwarzCurve := by
  rintro (h | h | h | h)
  · have hn : normSq ((t : ℂ) - (1 / 2 : ℂ)) = 1 / 4 := by
      rw [normSq_eq_norm_sq, h.1]
      norm_num
    norm_num [normSq_apply, sub_re, sub_im] at hn
    nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)]
  · simpa only [ofReal_im, lt_self_iff_false] using h.2.2.2
  · simpa only [ofReal_im, lt_self_iff_false] using h.2.2.2
  · have hh := congrArg Complex.im h
    rw [ofReal_im] at hh
    linarith [infinityValue_im_neg]

/-- The true real endpoints are boundary; the ACTUAL OPEN interval lies in the image. -/
theorem actual_real_clock_mem_image {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t : ℂ) ∈ schwarzImage := by
  have hpre : IsPreconnected (Complex.ofReal '' Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).isPreconnected.image _ Complex.continuous_ofReal.continuousOn
  have hoff : Complex.ofReal '' Ioo (0 : ℝ) 1 ⊆ originalSchwarzCurveᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    exact real_clock_off_curve hu
  have hx : (1 / 8 : ℂ) ∈ Complex.ofReal '' Ioo (0 : ℝ) 1 := by
    exact ⟨1 / 8, by norm_num, by norm_num⟩
  have hxD : (1 / 8 : ℂ) ∈ schwarzImage :=
    smallClockCone_subset_image (by norm_num [smallClockCone])
  exact preconnected_subset_schwarzImage hpre hoff hx hxD ⟨t, ht, rfl⟩

end WP.Analysis.PainleveClockDomain
