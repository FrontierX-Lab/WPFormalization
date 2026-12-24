import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ParabolicStripIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The original period-one cusp area is Lebesgue measure in reciprocal height,
also for a soft complex-valued Green correction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open WP.V5.Spectral.ActualTraceDeterministic
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.SchulzeExact

private theorem complex_width_one_strip_height_integral
    (f : ℝ → ℂ) (hf : Measurable f) (Y : ℝ)
    (hI : IntegrableOn (fun y => (y ^ 2 : ℝ)⁻¹ • f y) (Ioc 0 Y)) :
    let S := {z : ℍ | z.re ∈ Ico 0 1 ∧ z.im ≤ Y}
    IntegrableOn (fun z => f z.im) S ∧
      (∫ z in S,f z.im) = ∫ y in Ioc 0 Y,(y^2 : ℝ)⁻¹ • f y := by
  intro S
  have hNorm (y : ℝ) : ‖(y^2 : ℝ)⁻¹ • f y‖ = ‖f y‖ / y^2 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),div_eq_inv_mul]
  have hn : IntegrableOn (fun y => ‖f y‖ / y^2) (Ioc 0 Y) := by
    simp_rw [← hNorm]
    exact hI.norm
  have hR (y : ℝ) : ((y^2 : ℝ)⁻¹ • f y).re = (f y).re / y^2 := by
    rw [Complex.smul_re,div_eq_inv_mul,smul_eq_mul]
  have hM (y : ℝ) : ((y^2 : ℝ)⁻¹ • f y).im = (f y).im / y^2 := by
    rw [Complex.smul_im,div_eq_inv_mul,smul_eq_mul]
  have hr : IntegrableOn (fun y => (f y).re / y^2) (Ioc 0 Y) := by
    simp_rw [← hR]
    exact hI.re
  have hm : IntegrableOn (fun y => (f y).im / y^2) (Ioc 0 Y) := by
    simp_rw [← hM]
    exact hI.im
  have hnH := (width_one_strip_height_integral (fun y => ‖f y‖) hf.norm Y hn).1
  have hH : IntegrableOn (fun z : ℍ => f z.im) S := by
    refine ⟨(hf.comp UpperHalfPlane.continuous_im.measurable).aestronglyMeasurable,?_⟩
    exact (hasFiniteIntegral_norm_iff (fun z : ℍ => f z.im)).mp hnH.2
  refine ⟨hH,Complex.ext ?_ ?_⟩
  · change RCLike.re (∫ z in S,f z.im) = RCLike.re (∫ y in Ioc 0 Y,(y^2 : ℝ)⁻¹ • f y)
    rw [← integral_re hH,← integral_re hI]
    change (∫ z in S,(f z.im).re) = ∫ y in Ioc 0 Y,((y^2 : ℝ)⁻¹ • f y).re
    simp_rw [hR]
    exact (width_one_strip_height_integral _ (Complex.continuous_re.measurable.comp hf) Y hr).2
  · change RCLike.im (∫ z in S,f z.im) = RCLike.im (∫ y in Ioc 0 Y,(y^2 : ℝ)⁻¹ • f y)
    rw [← integral_im hH,← integral_im hI]
    change (∫ z in S,(f z.im).im) = ∫ y in Ioc 0 Y,((y^2 : ℝ)⁻¹ • f y).im
    simp_rw [hM]
    exact (width_one_strip_height_integral _ (Complex.continuous_im.measurable.comp hf) Y hm).2

/-- In the literal complete width-one strip of an actual normalized cusp,
the physical area of a reciprocal-height tail is exactly the standard real integral. -/
theorem original_cusp_period_reciprocal_height_integral
    (P : SL(2, ℝ)) (f : ℝ → ℂ) (hf : Measurable f) (A : ℝ) (hA : 0 < A)
    (hI : IntegrableOn f (Ioi A)) (hOff : ∀ a ≤ A, f a = 0) :
    let D := (fun z : ℍ => P • z) '' {z : ℍ | z.re ∈ Ico 0 1}
    IntegrableOn (fun z => f (((P⁻¹ • z : ℍ).im)⁻¹)) D ∧
      (∫ z in D,f (((P⁻¹ • z : ℍ).im)⁻¹)) = ∫ a in Ioi A,f a := by
  intro D
  let Y := A⁻¹
  have hY : 0 < Y := inv_pos.mpr hA
  let V := Ioo (0 : ℝ) Y
  let g (y : ℝ) := y⁻¹
  have hV : MeasurableSet V := measurableSet_Ioo
  have hD (y : ℝ) (hy : y ∈ V) : HasDerivWithinAt g (-(y^2)⁻¹) V y :=
    (hasDerivAt_inv hy.1.ne').hasDerivWithinAt
  have hg : Set.InjOn g V := inv_injective.injOn
  have hgV : g '' V = Ioi A := by
    ext a
    constructor
    · rintro ⟨y,hy,rfl⟩
      change A < y⁻¹
      rw [← inv_inv A]
      exact (inv_lt_inv₀ hY hy.1).mpr hy.2
    · intro ha
      have ha₀ : 0 < a := hA.trans ha
      exact ⟨a⁻¹,⟨inv_pos.mpr ha₀,(inv_lt_inv₀ ha₀ hA).mpr ha⟩,inv_inv a⟩
  have hAbs (y : ℝ) : |-(y^2)⁻¹| = (y^2)⁻¹ := by
    rw [abs_neg,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  obtain hIntegral := integral_image_eq_integral_abs_deriv_smul hV hD hg f
  have hInv := integrableOn_image_iff_integrableOn_abs_deriv_smul hV hD hg f
  rw [hgV] at hInv hIntegral
  simp_rw [hAbs] at hInv hIntegral
  have hb : Ioo (0 : ℝ) Y =ᵐ[volume] Ioc (0 : ℝ) Y := Ioo_ae_eq_Ioc
  have hInt : IntegrableOn (fun y => (y^2 : ℝ)⁻¹ • f (g y)) (Ioc 0 Y) :=
    (hInv.mp hI).congr_set_ae hb.symm
  have hChange : (∫ a in Ioi A,f a) = ∫ y in Ioc 0 Y,(y^2 : ℝ)⁻¹ • f (g y) := by
    exact hIntegral.trans (setIntegral_congr_set hb)
  let S := {z : ℍ | z.re ∈ Ico 0 1}
  let T := {z : ℍ | z.re ∈ Ico 0 1 ∧ z.im ≤ Y}
  let G (z : ℍ) := f (g z.im)
  have hS : MeasurableSet S := measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable
  have hT : MeasurableSet T :=
    hS.inter (measurableSet_Iic.preimage UpperHalfPlane.continuous_im.measurable)
  obtain ⟨hTInt,hTValue⟩ := complex_width_one_strip_height_integral (f ∘ g)
    (hf.comp measurable_inv) Y hInt
  have hEq : S.indicator G = T.indicator G := by
    funext z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      by_cases hy : z.im ≤ Y
      · rw [indicator_of_mem (show z ∈ T from ⟨hz,hy⟩)]
      · rw [indicator_of_notMem (show z ∉ T from fun h => hy h.2)]
        apply hOff
        change z.im⁻¹ ≤ A
        rw [← inv_inv A]
        exact (inv_le_inv₀ z.im_pos hY).mpr (le_of_not_ge hy)
    · rw [indicator_of_notMem hz,indicator_of_notMem (show z ∉ T from fun h => hz h.1)]
  have hSInt : IntegrableOn G S := (integrable_indicator_iff hS).mp
    (hEq.symm ▸ (integrable_indicator_iff hT).mpr hTInt)
  have hSValue : (∫ z in S,G z) = ∫ a in Ioi A,f a := by
    rw [← integral_indicator hS, hEq, integral_indicator hT]
    exact hTValue.trans hChange.symm
  have hEmb : MeasurableEmbedding (fun z : ℍ => P • z) := (Homeomorph.smul P).measurableEmbedding
  have hPres : MeasurePreserving (fun z : ℍ => P • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ P) volume
  let U (z : ℍ) := f (((P⁻¹ • z : ℍ).im)⁻¹)
  have hU : U ∘ (fun z : ℍ => P • z) = G := by
    funext z
    change f (((P⁻¹ • (P • z) : ℍ).im)⁻¹) = _
    rw [inv_smul_smul]
  have hPr : MeasurePreserving (fun z : ℍ => P • z)
      ((volume : Measure ℍ).restrict S) (volume.restrict D) := by
    refine ⟨hEmb.measurable,?_⟩
    have he := hEmb.restrict_map (volume : Measure ℍ) D
    rw [hPres.map_eq,show (fun z : ℍ => P • z) ⁻¹' D = S from
      preimage_image_eq _ hEmb.injective] at he
    exact he.symm
  refine ⟨(hPr.integrable_comp_emb hEmb).mp (hU.symm ▸ hSInt),?_⟩
  change (∫ z in D,U z) = _
  rw [← hPr.integral_comp hEmb U]
  change (∫ z in S,(U ∘ fun x : ℍ => P • x) z) = _
  rwa [hU]

end WP.V5.Spectral.SchulzeExact
