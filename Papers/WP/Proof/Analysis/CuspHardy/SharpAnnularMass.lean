import Papers.WP.Proof.Analysis.CuspHardy.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The sharp radial cusp energy inequality with a fixed annular mass term. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Spectral.CuspHardy

/-- The half-line cusp bound for the complex-valued smooth representatives
used in the literal actual eigenspace. Both real components are integrated;
no real-valued eigenfunction convention or half-area normalization is used. -/
theorem complex_halfline_cusp_hardy_exact (b:ℝ)(hb:0 < b)(f fp:ℝ→ℂ)
    (hf:∀u:ℝ,0 ≤ u→HasDerivAt f (fp u) u)
    (hfp:ContinuousOn fp (Ici (0:ℝ)))
    (hEnergy:IntegrableOn (fun u:ℝ=>‖fp u‖^2) (Ioi (0:ℝ))) :
    IntegrableOn (fun u:ℝ=>b^2*‖f u‖^2/(1+b*u)^2) (Ioi (0:ℝ)) ∧
    (∫u in Ioi (0:ℝ),b^2*‖f u‖^2/(1+b*u)^2) ≤
      2*b*‖f 0‖^2+4*(∫u in Ioi (0:ℝ),‖fp u‖^2) := by
  have hfre:∀u:ℝ,0 ≤ u→HasDerivAt (fun x=>(f x).re) (fp u).re u:=by
    intro u hu
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hf u hu)
  have hfim:∀u:ℝ,0 ≤ u→HasDerivAt (fun x=>(f x).im) (fp u).im u:=by
    intro u hu
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hf u hu)
  have hcre:ContinuousOn (fun u=>(fp u).re) (Ici (0:ℝ)):=
    Complex.continuous_re.comp_continuousOn hfp
  have hcim:ContinuousOn (fun u=>(fp u).im) (Ici (0:ℝ)):=
    Complex.continuous_im.comp_continuousOn hfp
  have hire:IntegrableOn (fun u:ℝ=>(fp u).re^2) (Ioi (0:ℝ)):=by
    have ha:AEStronglyMeasurable (fun u:ℝ=>(fp u).re^2) (volume.restrict (Ioi (0:ℝ))):=by
      have hc:ContinuousOn (fun u:ℝ=>(fp u).re^2) (Ioi (0:ℝ)):=by
        intro u hu
        exact ((hcre.mono Ioi_subset_Ici_self) u hu).pow 2
      exact hc.aestronglyMeasurable (μ:=volume) measurableSet_Ioi
    apply hEnergy.mono' ha
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),complex_norm_sq_split]
    nlinarith [sq_nonneg (fp u).im]
  have hiim:IntegrableOn (fun u:ℝ=>(fp u).im^2) (Ioi (0:ℝ)):=by
    have ha:AEStronglyMeasurable (fun u:ℝ=>(fp u).im^2) (volume.restrict (Ioi (0:ℝ))):=by
      have hc:ContinuousOn (fun u:ℝ=>(fp u).im^2) (Ioi (0:ℝ)):=by
        intro u hu
        exact ((hcim.mono Ioi_subset_Ici_self) u hu).pow 2
      exact hc.aestronglyMeasurable (μ:=volume) measurableSet_Ioi
    apply hEnergy.mono' ha
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),complex_norm_sq_split]
    nlinarith [sq_nonneg (fp u).re]
  obtain ⟨hmre,here⟩:=halfline_cusp_hardy_sharp b hb (fun u=>(f u).re) (fun u=>(fp u).re) hfre hcre hire
  obtain ⟨hmim,heim⟩:=halfline_cusp_hardy_sharp b hb (fun u=>(f u).im) (fun u=>(fp u).im) hfim hcim hiim
  have hm: (fun u:ℝ=>b^2*‖f u‖^2/(1+b*u)^2)=
      (fun u=>massDensity b (fun x=>(f x).re) u+massDensity b (fun x=>(f x).im) u):=by
    funext u
    rw [complex_norm_sq_split]
    unfold massDensity
    ring
  have hEsplit:(∫u in Ioi (0:ℝ),‖fp u‖^2)=
      (∫u in Ioi (0:ℝ),(fp u).re^2)+(∫u in Ioi (0:ℝ),(fp u).im^2):=by
    simp_rw [complex_norm_sq_split]
    exact integral_add hire hiim
  constructor
  · rw [hm]
    exact hmre.add hmim
  · rw [hm,integral_add hmre hmim,hEsplit,complex_norm_sq_split]
    linarith only [here, heim]


private theorem measurePreserving_translate_cusp_halfline (b : ℝ) :
    MeasurePreserving (MeasurableEquiv.addLeft b : ℝ → ℝ)
      (volume.restrict (Ioi 0)) (volume.restrict (Ioi b)) := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) b).restrict_preimage
    (measurableSet_Ioi (a := b))
  have hPre : (fun x : ℝ => b + x) ⁻¹' Ioi b = Ioi 0 := by
    ext x
    change b < b + x ↔ 0 < x
    constructor <;> intro hx <;> linarith
  rw [hPre] at h
  exact h

private theorem complex_cusp_hardy_from_height (b : ℝ) (hb : 0 < b)
    (f fp : ℝ → ℂ) (hf : ∀ y ∈ Ici b, HasDerivAt f (fp y) y)
    (hfp : ContinuousOn fp (Ici b)) (hE : IntegrableOn (fun y => ‖fp y‖ ^ 2) (Ioi b)) :
    (∫ y in Ioi b, ‖f y‖ ^ 2 / y ^ 2) ≤
      2 * (‖f b‖ ^ 2 / b) + 4 * (∫ y in Ioi b, ‖fp y‖ ^ 2) := by
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addLeft b
  have hMap := measurePreserving_translate_cusp_halfline b
  have he (u : ℝ) : e u = b + u := rfl
  have hE' : IntegrableOn (fun u => ‖fp (b + u)‖ ^ 2) (Ioi 0) :=
    (hMap.integrable_comp_emb e.measurableEmbedding).mpr hE
  have hf' (u : ℝ) (hu : 0 ≤ u) : HasDerivAt (fun t => f (b + t)) (fp (b + u)) u :=
    (hf (b + u) (le_add_of_nonneg_right hu)).comp_const_add b u
  have hfp' : ContinuousOn (fun u => fp (b + u)) (Ici 0) :=
    hfp.comp (continuous_const.add continuous_id).continuousOn
      (fun u hu => by
        change b ≤ b + u
        exact le_add_of_nonneg_right (show 0 ≤ u from hu))
  have hH := (complex_halfline_cusp_hardy_exact b⁻¹ (inv_pos.mpr hb)
    (fun u => f (b + u)) (fun u => fp (b + u)) hf' hfp' hE').2
  have hMass : (∫ u in Ioi (0 : ℝ), b⁻¹ ^ 2 * ‖f (b + u)‖ ^ 2 / (1 + b⁻¹ * u) ^ 2) =
      ∫ y in Ioi b, ‖f y‖ ^ 2 / y ^ 2 := by
    rw [← hMap.integral_comp' (f := e) (fun y => ‖f y‖ ^ 2 / y ^ 2)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hPos : 0 < b + u := add_pos hb hu
    rw [he, show 1 + b⁻¹ * u = (b + u) / b by field_simp]
    field_simp [hb.ne', hPos.ne']
  have hEnergy : (∫ u in Ioi (0 : ℝ), ‖fp (b + u)‖ ^ 2) = ∫ y in Ioi b, ‖fp y‖ ^ 2 := by
    simpa only [he] using hMap.integral_comp' (f := e) (fun y => ‖fp y‖ ^ 2)
  rw [hMass, hEnergy] at hH
  simpa only [add_zero, div_eq_inv_mul, mul_assoc] using hH

/-- Sharp cusp control at any positive starting height. Choosing the outer
height to be twice the inner height keeps the coefficient of annular mass four. -/
theorem complex_cusp_hardy_with_annular_mass_at_height
    (a : ℝ) (ha : 0 < a)
    (f fp : ℝ → ℂ) (hf : ∀ y ∈ Ici a, HasDerivAt f (fp y) y)
    (hfp : ContinuousOn fp (Ici a))
    (hM : IntegrableOn (fun y => ‖f y‖ ^ 2 / y ^ 2) (Ioi a))
    (hE : IntegrableOn (fun y => ‖fp y‖ ^ 2) (Ioi a)) :
    (∫ y in Ioi (2 * a), ‖f y‖ ^ 2 / y ^ 2) ≤
      4 * (∫ y in Ioi a, ‖fp y‖ ^ 2) +
      4 * (∫ y in Ioc a (2 * a), ‖f y‖ ^ 2 / y ^ 2) := by
  let M (y : ℝ) := ‖f y‖ ^ 2 / y ^ 2
  have hMnonneg (y : ℝ) : 0 ≤ M y := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hFc : ContinuousOn f (Icc a (2 * a)) :=
    fun y hy => (hf y hy.1).continuousAt.continuousWithinAt
  have hMc : ContinuousOn M (Icc a (2 * a)) :=
    (hFc.norm.pow 2).div (continuous_id.pow 2).continuousOn
      (fun y hy => pow_ne_zero _ (ne_of_gt (ha.trans_le hy.1)))
  obtain ⟨b, hb, hMin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : a ≤ 2 * a)) hMc
  have hb₀ : 0 < b := ha.trans_le hb.1
  have hAnn : a * M b ≤ ∫ y in Ioc a (2 * a), M y := by
    have hConst : (∫ _ in Ioc a (2 * a), M b) = a * M b := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
      rw [smul_eq_mul]
      ring
    rw [← hConst]
    have hConstInt : IntegrableOn (fun _ : ℝ => M b) (Ioc a (2 * a)) volume :=
      integrableOn_const (by simp [Real.volume_Ioc])
    apply integral_mono_ae hConstInt (hM.mono_set Ioc_subset_Ioi_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hMin ⟨hy.1.le, hy.2⟩
  have hI : Ioi b ⊆ Ioi a := fun _ hy => hb.1.trans_lt hy
  have hH := complex_cusp_hardy_from_height b hb₀ f fp
    (fun y hy => hf y (hb.1.trans hy)) (hfp.mono (Ici_subset_Ici.mpr hb.1)) (hE.mono_set hI)
  have hTail : (∫ y in Ioi (2 * a), M y) ≤ ∫ y in Ioi b, M y :=
    integral_mono_measure (Measure.restrict_mono (fun (y : ℝ) (hy : y ∈ Ioi (2 * a)) => hb.2.trans_lt hy) le_rfl)
      (Eventually.of_forall hMnonneg) (hM.mono_set hI)
  have hEnergy : (∫ y in Ioi b, ‖fp y‖ ^ 2) ≤ ∫ y in Ioi a, ‖fp y‖ ^ 2 :=
    integral_mono_measure (Measure.restrict_mono hI le_rfl)
      (Eventually.of_forall fun _ => sq_nonneg _) hE
  have hEdge : 2 * (‖f b‖ ^ 2 / b) ≤ 4 * (a * M b) := by
    have hMass : ‖f b‖ ^ 2 / b = b * M b := by
      dsimp only [M]
      field_simp [hb₀.ne']
    rw [hMass]
    nlinarith only [mul_le_mul_of_nonneg_right hb.2 (hMnonneg b)]
  change ∫ y in Ioi b, M y ≤ _ at hH
  linarith only [hTail, hH, hEnergy, hEdge, hAnn]

/-- The fixed unit-height case of the sharp annular estimate. -/
theorem complex_cusp_hardy_with_annular_mass
    (f fp : ℝ → ℂ) (hf : ∀ y ∈ Ici (1 : ℝ), HasDerivAt f (fp y) y)
    (hfp : ContinuousOn fp (Ici (1 : ℝ)))
    (hM : IntegrableOn (fun y => ‖f y‖ ^ 2 / y ^ 2) (Ioi 1))
    (hE : IntegrableOn (fun y => ‖fp y‖ ^ 2) (Ioi 1)) :
    (∫ y in Ioi (2 : ℝ), ‖f y‖ ^ 2 / y ^ 2) ≤
      4 * (∫ y in Ioi (1 : ℝ), ‖fp y‖ ^ 2) +
      4 * (∫ y in Ioc (1 : ℝ) 2, ‖f y‖ ^ 2 / y ^ 2) := by
  simpa using complex_cusp_hardy_with_annular_mass_at_height 1 (by norm_num)
    f fp hf hfp hM hE

end WP.V5.Spectral.CuspHardy
