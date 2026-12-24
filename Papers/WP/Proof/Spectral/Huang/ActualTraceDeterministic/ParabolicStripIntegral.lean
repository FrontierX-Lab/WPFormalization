import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ParabolicCoordinates
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.TruncatedCuspSupport
import Papers.WP.Proof.Geometry.ActualCuspCoordinate.Density

/-! The signed parabolic contribution on a literal period-one coordinate
strip, with its original hyperbolic area and lifted truncation. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.ActualTraceDeterministic

open MeasureTheory Set WP.V5.Stage1.CuspCoordinate
open Filter
open scoped UpperHalfPlane ENNReal

/-- Measurability of the actual inverse Abel kernel with the lower
integration variable moving over its domain. -/
theorem measurable_radial_kernel (f : ℝ → ℝ) (hf : Measurable (deriv f)) :
    Measurable (DetectorProof.radialKernel f) := by
  let F (p : ℝ×ℝ) := {q : ℝ×ℝ | q.1 < q.2}.indicator
    (fun q => deriv f q.2 / Real.sqrt (Real.cosh q.2-Real.cosh q.1)) p
  have hS : MeasurableSet {q : ℝ×ℝ | q.1 < q.2} := measurableSet_lt measurable_fst measurable_snd
  have hF : Measurable F :=
    ((hf.comp measurable_snd).div (by fun_prop)).indicator hS
  have hM : Measurable (fun r => -(1/(Real.sqrt 2*Real.pi)) * ∫ u, F (r,u)) :=
    hF.stronglyMeasurable.integral_prod_right.measurable.const_mul _
  convert hM using 1
  funext r
  unfold DetectorProof.radialKernel
  congr 1
  exact (integral_indicator measurableSet_Ioi).symm

/-- Integration of a height test over one horizontal period uses exactly
the ordinary physical Poincaré area. -/
theorem width_one_strip_height_integral (f : ℝ → ℝ) (hf : Measurable f) (Y : ℝ)
    (hI : IntegrableOn (fun y => f y / y ^ 2) (Ioc 0 Y) volume) :
    IntegrableOn (fun z : ℍ => f z.im) {z : ℍ | z.re ∈ Ico 0 1 ∧ z.im ≤ Y} volume ∧
      (∫ z in {z : ℍ | z.re ∈ Ico 0 1 ∧ z.im ≤ Y}, f z.im) =
        ∫ y in Ioc 0 Y, f y/y^2 := by
  let S := {z : ℍ | z.re ∈ Ico 0 1 ∧ z.im ≤ Y}
  let V := (Ico (0:ℝ) 1) ×ˢ (Ioc 0 Y)
  let e := Complex.measurableEquivRealProd.symm
  have hS : MeasurableSet S :=
    (measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable).inter
      (measurableSet_Iic.preimage UpperHalfPlane.continuous_im.measurable)
  have hImage : UpperHalfPlane.coe '' S = e '' V := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨(w.re,w.im),⟨hw.1,⟨w.im_pos,hw.2⟩⟩,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨⟨p.1,p.2⟩,hp.2.1⟩,⟨hp.1,hp.2.2⟩,rfl⟩
  let g (z : ℂ) := (1/z.im^2) * f z.im
  let h (y : ℝ) := f y/y^2
  have hF : g ∘ e = fun p : ℝ×ℝ => h p.2 := by
    funext p
    change (1/p.2^2)*f p.2 = f p.2/p.2^2
    ring
  let μ := (volume : Measure ℝ).restrict (Ico 0 1)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 Y)
  let : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ,Real.volume_Ico]
  have hp : Integrable (fun p : ℝ×ℝ => h p.2) (μ.prod ν) := hI.comp_snd μ
  have hPV : IntegrableOn (fun p : ℝ×ℝ => h p.2) V (volume.prod volume) := by
    dsimp only [V,IntegrableOn]
    rw [← Measure.prod_restrict]
    exact hp
  have heV : MeasurePreserving e ((volume : Measure (ℝ×ℝ)).restrict V)
      ((volume : Measure ℂ).restrict (e '' V)) := by
    refine ⟨e.measurable,?_⟩
    have he := e.measurableEmbedding.restrict_map (volume : Measure (ℝ×ℝ)) (e '' V)
    rw [Complex.volume_preserving_equiv_real_prod.symm.map_eq,
        preimage_image_eq _ e.injective] at he
    exact he.symm
  have hg : Integrable g ((volume : Measure ℂ).restrict (e '' V)) :=
    (heV.integrable_comp_emb e.measurableEmbedding).mp (by
      rwa [hF, Measure.volume_eq_prod])
  let d (z : ℂ) := ENNReal.ofReal (1/z.im^2)
  have hd : Measurable d := by unfold d; fun_prop
  have hFden : Integrable (fun z : ℂ => f z.im)
      (((volume : Measure ℂ).restrict (e '' V)).withDensity d) := by
    apply (integrable_withDensity_iff_integrable_smul' hd
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    have hNonneg (z : ℂ) : 0 ≤ 1/z.im^2 := by positivity
    simpa only [d, ENNReal.toReal_ofReal (hNonneg _), smul_eq_mul] using hg
  have hArea : MeasurePreserving (fun z : ℍ => (z:ℂ)) ((volume : Measure ℍ).restrict S)
      (((volume : Measure ℂ).restrict (e '' V)).withDensity d) :=
    ⟨UpperHalfPlane.measurable_coe, (coordinate_area_measure S hS).trans (by rw [hImage])⟩
  refine ⟨hArea.integrable_comp_of_integrable hFden, ?_⟩
  change (∫ z in S, f (z:ℂ).im) = _
  rw [coordinate_area_integral S hS (fun z => f z.im) (hf.comp Complex.continuous_im.measurable)]
  change (∫ z in UpperHalfPlane.coe '' S, g z) = _
  rw [hImage, Complex.volume_preserving_equiv_real_prod.symm.setIntegral_image_emb
    e.measurableEmbedding]
  change (∫ p in V, (g ∘ e) p) = _
  rw [hF]
  dsimp only [V]
  rw [Measure.volume_eq_prod, setIntegral_prod _ hPV]
  change (∫ _ in Ico (0:ℝ) 1, ∫ y in Ioc 0 Y, h y) = _
  rw [setIntegral_const]
  simp [measureReal_def, Real.volume_Ico, h]

end WP.V5.Spectral.ActualTraceDeterministic

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.ActualTraceDeterministic
open WP.V5.Spectral.UniformCusps
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

variable {Γ : Representation.SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)

/-- The integral in one actual period-one strip, before conjugacy-class
unfolding of the original deck sum, equals the original parabolic scalar.
The original kernel, area, translation powers, and truncation are retained. -/
theorem source_original_parabolic_width_one_strip
    (b : HuangBump) (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hTests : ∀ j : ℕ, 1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B)
    (Q : ℕ) (q : Polynomial ℝ) (hDeg : (Polynomial.X*q).natDegree ≤ Q)
    (i : Fin C.atlas.count) :
    let P := C.atlas.scaling i
    let γ := C.atlas.generator i
    let H := huangPolynomialTest b (Polynomial.X*q)
    let Y := truncationHeight L Q
    let E := ((⋃ j : Fin C.atlas.count, OrbitSurface.projection C.lift.group ''
          ((fun w : ℍ => C.atlas.scaling j • w) '' {w : ℍ | Y < w.im}))ᶜ)
    (∑' k : ℤ, if k = 0 then 0 else
      ∫ z in {z : ℍ | z.re ∈ Ico 0 1 ∧ z.im ≤ Y},
        (E.indicator (fun _ => radialKernel H (dist (P • z)
          ((((γ^k : C.lift.group) : SL(2,ℝ))) • (P • z)))))
          (OrbitSurface.projection C.lift.group (P • z))) = parabolicTerm b q L Q := by
  intro P γ H Y E
  let T := (Q:ℝ)*L
  have hY : 0 < Y := by unfold Y truncationHeight; positivity
  have hT₀ : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) hL
  have hScale : 2*Real.sinh (T/2) ≤ Y := by
    have hExp : Real.exp (T/2) ≤ Real.exp T := Real.exp_le_exp.mpr (by linarith)
    have hDec : 0 < Real.exp (-(T/2)) := Real.exp_pos _
    have hPos : 0 < Real.exp T := Real.exp_pos _
    rw [Real.sinh_eq]
    change 2*((Real.exp (T/2)-Real.exp (-(T/2)))/2) ≤ 3*Real.exp (L*(Q:ℝ))
    rw [mul_comm L (Q:ℝ)]
    change _ ≤ 3*Real.exp T
    linarith only [hExp,hDec,hPos]
  have hT := CriticalCountProof.polynomial_test_admissible b L B hL hB
    hTests (Polynomial.X*q) Q hDeg
  have hSupp (u : ℝ) (hu : T < u) : H u = 0 := hT.2.2.2.2.2 u (hu.trans_le (le_abs_self u))
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) H := original_polynomial_test_smooth b (Polynomial.X*q)
  have hMeasD : Measurable (deriv H) := (hSmooth.continuous_deriv (by simp)).measurable
  have hDeriv : Integrable (deriv H) :=
    (hSmooth.continuous_deriv (by simp)).integrable_of_hasCompactSupport
      (huang_test_hasCompactSupport hT).deriv
  have hAbs := (abel_weighted_absolute_integral (deriv H) hMeasD hDeriv.integrableOn).1
  have hSupport (r : ℝ) (hr : T ≤ r) : radialKernel H r = 0 :=
    radialKernel_zero_outside H T hSupp hr
  rw [original_parabolic_term_eq_cusp_translation_sum b L B hL hB hTests Q q hDeg]
  apply tsum_congr
  intro k
  by_cases hk : k = 0
  · simp [hk]
  simp only [ite_eq_right hk]
  let V (y : ℝ) := radialKernel H (2*Real.arsinh (|(k:ℝ)|/(2*y)))
  have hk₀ : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hHeight : Measurable (fun y : ℝ => |(k:ℝ)|/(2*y)) :=
    measurable_const.div (measurable_id.const_mul 2)
  have hV : Measurable V := (measurable_radial_kernel H hMeasD).comp
    ((Real.continuous_arsinh.measurable.comp hHeight).const_mul 2)
  have hI : IntegrableOn (fun y => V y/y^2) (Ioc 0 Y) volume :=
    (cusp_translation_integral (radialKernel H) hY (abs_pos.mpr hk₀) hAbs hSupport).1
  change _ = ∫ y in Ioc 0 Y, V y/y^2
  rw [← (width_one_strip_height_integral V hV Y hI).2]
  apply setIntegral_congr_fun
    ((measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable).inter
      (measurableSet_Iic.preimage UpperHalfPlane.continuous_im.measurable))
  intro z hz
  have hDist : dist (P • z) (((γ^k : C.lift.group):SL(2,ℝ)) • (P • z)) =
      2*Real.arsinh (|(k:ℝ)|/(2*z.im)) := by
    rw [Subgroup.coe_zpow,framed_parabolic_zpow P γ 1
      (generator_signed_frame C i),mul_one,(isometry_smul ℍ P).dist_eq,horizontal_displacement]
  dsimp only
  rw [hDist]
  exact source_parabolic_kernel_full_strip C H T Y hY hScale hSupp i k hk z hz.2

end WP.V5.AmbientSpectral
