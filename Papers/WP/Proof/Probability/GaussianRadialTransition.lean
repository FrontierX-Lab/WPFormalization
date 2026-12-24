import Papers.WP.Proof.Probability.GaussianPairRadialLaw
import Papers.WP.Proof.Probability.BrownianKilledHeatKernel
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Radial convolution of the axial Gaussian with the two independent
lateral coordinates. The lower-barrier kernel uses the same variance. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1100000

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

/-- The radius in terms of the axial coordinate and squared lateral radius. -/
def axialRadius (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1^2+p.2)

private def lateralDensity (T : ℝ≥0) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2*(T:ℝ))⁻¹ * Real.exp (-((2*(T:ℝ))⁻¹*s)))

private def radialDensity (T : ℝ≥0) (z y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (y/(T:ℝ) * Real.exp (-(y^2-z^2)/(2*(T:ℝ))))

private theorem expMeasure_eq_lateralDensity (T : ℝ≥0) :
    expMeasure ((2*(T:ℝ))⁻¹) =
      (volume.restrict (Ioi (0:ℝ))).withDensity (lateralDensity T) := by
  have h (s : ℝ) (hs : s ≠ 0) : exponentialPDF ((2*(T:ℝ))⁻¹) s =
      (Ioi (0:ℝ)).indicator (lateralDensity T) s := by
    rw [exponentialPDF_eq]
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · rw [ite_eq_right (not_le_of_gt hneg), ENNReal.ofReal_zero,
        indicator_of_notMem (show s ∉ Ioi (0:ℝ) from not_lt_of_ge hneg.le)]
    · rw [ite_eq_left hpos.le, indicator_of_mem (show s ∈ Ioi (0:ℝ) from hpos)]
      rfl
  have hzero : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 := by
    rw [ae_iff]
    simp
  have he : ∀ᵐ s ∂(volume : Measure ℝ),
      exponentialPDF ((2*(T:ℝ))⁻¹) s = (Ioi (0:ℝ)).indicator (lateralDensity T) s :=
    hzero.mono h
  have hμ : expMeasure ((2*(T:ℝ))⁻¹) = volume.withDensity (exponentialPDF ((2*(T:ℝ))⁻¹)) := rfl
  rw [hμ, withDensity_congr_ae he]
  apply Measure.ext
  intro u hu
  rw [withDensity_apply _ hu, withDensity_apply _ hu, lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Measure.restrict_restrict hu, inter_comm]

private theorem lateral_radius_lintegral (T : ℝ≥0) (hT : 0 < T) (z : ℝ)
    (φ : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ioi (0:ℝ), lateralDensity T s * φ (Real.sqrt (z^2+s))) =
      ∫⁻ y in Ioi |z|, radialDensity T z y * φ y := by
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  let f (y : ℝ) := y^2-z^2
  have hSq : |z|^2 = z^2 := sq_abs z
  have hImage : f '' Ioi |z| = Ioi (0:ℝ) := by
    ext s
    constructor
    · rintro ⟨y, hy, rfl⟩
      change 0 < y^2-z^2
      have hY : |z| < y := hy
      have hy0 : 0 ≤ y := (abs_nonneg z).trans hY.le
      have hh := (sq_lt_sq₀ (abs_nonneg z) hy0).mpr hY
      rwa [hSq, ← sub_pos] at hh
    · intro hs
      have hs0 : 0 < s := hs
      have hr : 0 ≤ z^2+s := by positivity
      let y := Real.sqrt (z^2+s)
      have hy : y ∈ Ioi |z| := by
        apply (sq_lt_sq₀ (abs_nonneg z) (Real.sqrt_nonneg _)).mp
        rw [hSq, Real.sq_sqrt hr]
        linarith
      refine ⟨y, hy, ?_⟩
      change (Real.sqrt (z^2+s))^2-z^2 = s
      rw [Real.sq_sqrt hr]
      ring
  have hDeriv (y : ℝ) (_ : y ∈ Ioi |z|) : HasDerivWithinAt f (2*y) (Ioi |z|) y := by
    apply HasDerivAt.hasDerivWithinAt
    convert (hasDerivAt_pow 2 y).sub_const (z^2) using 1
    simp
  have hInj : InjOn f (Ioi |z|) := by
    intro y hy w hw he
    have hy0 : 0 ≤ y := (abs_nonneg z).trans hy.le
    have hw0 : 0 ≤ w := (abs_nonneg z).trans hw.le
    apply (sq_eq_sq₀ hy0 hw0).mp
    change y^2-z^2 = w^2-z^2 at he
    linarith
  rw [← hImage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hDeriv hInj]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have hy0 : 0 ≤ y := (abs_nonneg z).trans hy.le
  have hRoot : Real.sqrt (z^2+f y) = y := by
    rw [show z^2+f y = y^2 by unfold f; ring, Real.sqrt_sq hy0]
  change ENNReal.ofReal |2*y| * (lateralDensity T (f y) * φ (Real.sqrt (z^2+f y))) =
    radialDensity T z y * φ y
  rw [hRoot, ← mul_assoc, abs_of_nonneg (by positivity : 0 ≤ 2*y)]
  unfold lateralDensity radialDensity f
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*y)]
  congr 2
  rw [show (2*(T:ℝ))⁻¹*(y^2-z^2) = (y^2-z^2)/(2*(T:ℝ)) by ring]
  field_simp [hT'.ne']

private theorem integral_exp_linear_Ioo (a y : ℝ) (ha : 0 < a) (hy : 0 < y) :
    (∫ z in Ioo (-y) y, Real.exp (a*z)) =
      a⁻¹ * (Real.exp (a*y) - Real.exp (a*(-y))) := by
  have hD (z : ℝ) : HasDerivAt (fun t => a⁻¹ * Real.exp (a*t)) (Real.exp (a*z)) z := by
    convert (((hasDerivAt_id z).const_mul a).exp.const_mul a⁻¹) using 1
    · rfl
    · simp only [id_eq, mul_one]
      field_simp [ha.ne']
  have hc : Continuous (fun z : ℝ => Real.exp (a*z)) := by fun_prop
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith : -y ≤ y),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hD z) (hc.intervalIntegrable (-y) y)]
  ring

private theorem gaussian_axial_density (T : ℝ≥0) (hT : 0 < T) (x y : ℝ)
    (hx : 0 < x) (hy : 0 < y) :
    (∫⁻ z in Ioo (-y) y, gaussianPDF x T z * radialDensity T z y) =
      ENNReal.ofReal (y/x) * (gaussianPDF x T y - gaussianPDF (-x) T y) := by
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  let c := (Real.sqrt (2*Real.pi*(T:ℝ)))⁻¹
  let a := x/(T:ℝ)
  let b := -(y^2+x^2)/(2*(T:ℝ))
  let d := y/(T:ℝ)*c
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have ha : 0 < a := by unfold a; positivity
  have hExpand (z : ℝ) : gaussianPDF x T z * radialDensity T z y =
      ENNReal.ofReal ((d*Real.exp b)*Real.exp (a*z)) := by
    unfold gaussianPDF gaussianPDFReal radialDensity
    change ENNReal.ofReal (c * Real.exp (-(z-x)^2/(2*(T:ℝ)))) *
      ENNReal.ofReal (y/(T:ℝ) * Real.exp (-(y^2-z^2)/(2*(T:ℝ)))) = _
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c * Real.exp (-(z-x)^2/(2*(T:ℝ))))]
    congr 1
    have hb : -(z-x)^2/(2*(T:ℝ)) + -(y^2-z^2)/(2*(T:ℝ)) = b+a*z := by
      dsimp [a,b]
      field_simp [hT'.ne']
      ring
    calc
      _ = d * (Real.exp (-(z-x)^2/(2*(T:ℝ))) * Real.exp (-(y^2-z^2)/(2*(T:ℝ)))) := by
        dsimp [d]
        ring
      _ = _ := by rw [← Real.exp_add, hb, Real.exp_add]; ring
  have hE : Continuous (fun z : ℝ => Real.exp (a*z)) := by fun_prop
  have hInt : IntegrableOn (fun z : ℝ => (d*Real.exp b)*Real.exp (a*z)) (Ioo (-y) y) :=
    ((hE.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self).const_mul _
  have hNN : 0 ≤ᵐ[volume.restrict (Ioo (-y) y)]
      (fun z : ℝ => (d*Real.exp b)*Real.exp (a*z)) := ae_of_all _ fun _ => by positivity
  rw [setLIntegral_congr_fun measurableSet_Ioo (fun z _ => hExpand z),
    ← ofReal_integral_eq_lintegral_ofReal hInt hNN, integral_const_mul,
    integral_exp_linear_Ioo a y ha hy]
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_sub _ (gaussianPDFReal_nonneg (-x) T y),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ y/x)]
  congr 1
  change (d * Real.exp b) * (a⁻¹ * (Real.exp (a*y)-Real.exp (a*(-y)))) =
    y/x * (c*Real.exp (-(y-x)^2/(2*(T:ℝ))) - c*Real.exp (-(y-(-x))^2/(2*(T:ℝ))))
  have hCoeff : d*a⁻¹ = y/x*c := by
    dsimp [d,a]
    field_simp [hT'.ne', hx.ne']
  have h₁ : Real.exp b * Real.exp (a*y) = Real.exp (-(y-x)^2/(2*(T:ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [b,a]
    field_simp [hT'.ne']
    ring
  have h₂ : Real.exp b * Real.exp (a*(-y)) = Real.exp (-(y-(-x))^2/(2*(T:ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [b,a]
    field_simp [hT'.ne']
    ring
  calc
    _ = (d*a⁻¹) * (Real.exp b*Real.exp (a*y) - Real.exp b*Real.exp (a*(-y))) := by ring
    _ = _ := by rw [hCoeff,h₁,h₂]; ring

private theorem measurable_axialRadius : Measurable axialRadius := by
  unfold axialRadius
  fun_prop

private theorem axialRadius_lintegral (T : ℝ≥0) (hT : 0 < T) (x : ℝ)
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ p, φ (axialRadius p) ∂(gaussianReal x T).prod (expMeasure ((2*(T:ℝ))⁻¹))) =
      ∫⁻ y in Ioi (0:ℝ), (∫⁻ z in Ioo (-y) y, gaussianPDF x T z * radialDensity T z y) * φ y := by
  let g := gaussianPDF x T
  let L := lateralDensity T
  let r := radialDensity T
  let S : Set (ℝ × ℝ) := {p | |p.1| < p.2}
  let H : ℝ × ℝ → ℝ≥0∞ := S.indicator (fun p => g p.1 * r p.1 p.2 * φ p.2)
  have hV : MeasurableSet S := measurableSet_lt
    (show Measurable (fun p : ℝ × ℝ => |p.1|) from by fun_prop) measurable_snd
  have hg : Measurable g := measurable_gaussianPDF _ _
  have hL : Measurable L := by unfold L lateralDensity; fun_prop
  have hr : Measurable (fun p : ℝ × ℝ => r p.1 p.2) := by unfold r radialDensity; fun_prop
  have hH : Measurable H := (((hg.comp measurable_fst).mul hr).mul
    (hφ.comp measurable_snd)).indicator hV
  have hQ : Measurable (fun p => φ (axialRadius p)) := hφ.comp measurable_axialRadius
  have hInn (z : ℝ) : Measurable (fun y => r z y * φ y) :=
    (hr.comp (measurable_const.prodMk measurable_id)).mul hφ
  have hX (z : ℝ) : (∫⁻ y, H (z,y)) = g z * ∫⁻ y in Ioi |z|, r z y * φ y := by
    calc
      _ = ∫⁻ y, (Ioi |z|).indicator (fun y => g z * (r z y * φ y)) y := by
        apply lintegral_congr
        intro y
        change S.indicator (fun p => g p.1 * r p.1 p.2 * φ p.2) (z,y) = _
        by_cases hy : |z| < y
        · rw [indicator_of_mem (show (z,y) ∈ S from hy),
            indicator_of_mem (show y ∈ Ioi |z| from hy)]
          exact mul_assoc _ _ _
        · rw [indicator_of_notMem (show (z,y) ∉ S from hy),
            indicator_of_notMem (show y ∉ Ioi |z| from hy)]
      _ = _ := by rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ (hInn z)]
  have hY (y : ℝ) : (∫⁻ z, H (z,y)) = (∫⁻ z in Ioo (-y) y, g z * r z y) * φ y := by
    calc
      _ = ∫⁻ z, (Ioo (-y) y).indicator (fun z => g z * r z y * φ y) z := by
        apply lintegral_congr
        intro z
        change S.indicator (fun p => g p.1 * r p.1 p.2 * φ p.2) (z,y) = _
        by_cases hz : |z| < y
        · rw [indicator_of_mem (show (z,y) ∈ S from hz),
            indicator_of_mem (show z ∈ Ioo (-y) y from abs_lt.mp hz)]
        · rw [indicator_of_notMem (show (z,y) ∉ S from hz),
            indicator_of_notMem (show z ∉ Ioo (-y) y from fun hz' => hz (abs_lt.mpr hz'))]
      _ = _ := by
        have hSlice : Measurable (fun z => g z * r z y) :=
          hg.mul (hr.comp (measurable_id.prodMk measurable_const))
        rw [lintegral_indicator measurableSet_Ioo, lintegral_mul_const _ hSlice]
  calc
    _ = ∫⁻ z, g z * ∫⁻ s in Ioi (0:ℝ), L s * φ (Real.sqrt (z^2+s)) := by
      rw [gaussianReal_of_var_ne_zero _ hT.ne', expMeasure_eq_lateralDensity,
        lintegral_prod _ hQ.aemeasurable,
        lintegral_withDensity_eq_lintegral_mul _ hg hQ.lintegral_prod_right']
      apply lintegral_congr
      intro z
      simp only [Pi.mul_apply]
      have hSection : Measurable (fun s => φ (axialRadius (z,s))) :=
        hQ.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_withDensity_eq_lintegral_mul _ hL hSection]
      rfl
    _ = ∫⁻ z, ∫⁻ y, H (z,y) := by
      apply lintegral_congr
      intro z
      rw [hX, lateral_radius_lintegral T hT z φ]
    _ = ∫⁻ y, ∫⁻ z, H (z,y) := lintegral_lintegral_swap hH.aemeasurable
    _ = _ := by
      rw [← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro y
      rw [hY]
      by_cases hy : 0 < y
      · rw [indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy)]
      · have hEmpty : Ioo (-y) y = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.2
          intro z hz
          have hz₁ := hz.1
          have hz₂ := hz.2
          exact hy (by linarith)
        rw [indicator_of_notMem (show y ∉ Ioi (0:ℝ) from hy), hEmpty, setLIntegral_empty, zero_mul]

/-- The axial/lateral Gaussian radius is the exact `y/x` transform of the
half-line Wiener kernel for every positive initial radius `x`. -/
theorem gaussian_axial_radial_kernel (T : ℝ≥0) (hT : 0 < T) (x : ℝ) (hx : 0 < x) :
    ((gaussianReal x T).prod (expMeasure ((2*(T:ℝ))⁻¹))).map axialRadius =
      (killedWienerEndpoint T x).withDensity (fun y => ENNReal.ofReal (y/x)) := by
  let f (y : ℝ) := gaussianPDF x T y - gaussianPDF (-x) T y
  let g (y : ℝ) := ENNReal.ofReal (y/x)
  have hf : Measurable f := (measurable_gaussianPDF _ _).sub (measurable_gaussianPDF _ _)
  have hg : Measurable g := by unfold g; fun_prop
  rw [killedWienerEndpoint_eq_withDensity T hT x hx.le, ← Measure.restrict_congr_set Ioi_ae_eq_Ici,
    ← withDensity_mul _ hf hg]
  apply Measure.ext_of_lintegral
  intro φ hφ
  rw [lintegral_map hφ measurable_axialRadius, axialRadius_lintegral T hT x φ hφ,
    lintegral_withDensity_eq_lintegral_mul _ (hf.mul hg) hφ]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp only [Pi.mul_apply]
  rw [gaussian_axial_density T hT x y hx hy]
  exact congrArg (fun p => p*φ y) (mul_comm _ _)

/-- The literal three independent Gaussian coordinates, with the
starting vector placed on the first axis. -/
theorem gaussian_three_coordinate_radial_kernel (T : ℝ≥0) (hT : 0 < T) (x : ℝ) (hx : 0 < x) :
    ((gaussianReal x T).prod ((gaussianReal 0 T).prod (gaussianReal 0 T))).map
      (fun p : ℝ × (ℝ × ℝ) => Real.sqrt (p.1^2+(p.2.1^2+p.2.2^2))) =
      (killedWienerEndpoint T x).withDensity (fun y => ENNReal.ofReal (y/x)) := by
  have hM : Measurable lateralSquare := by unfold lateralSquare; fun_prop
  change ((gaussianReal x T).prod ((gaussianReal 0 T).prod (gaussianReal 0 T))).map
    (axialRadius ∘ Prod.map id lateralSquare) = _
  rw [← Measure.map_map measurable_axialRadius (measurable_id.prodMap hM),
    ← Measure.map_prod_map _ _ measurable_id hM, Measure.map_id,
    gaussianPair_lateralSquare_eq_expMeasure T hT, gaussian_axial_radial_kernel T hT x hx]

private theorem gaussian_axial_density_zero (T : ℝ≥0) (hT : 0 < T) (y : ℝ) (hy : 0 < y) :
    (∫⁻ z in Ioo (-y) y, gaussianPDF 0 T z * radialDensity T z y) =
      ENNReal.ofReal (2*y^2/(T:ℝ)) * gaussianPDF 0 T y := by
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  let c := (Real.sqrt (2*Real.pi*(T:ℝ)))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hId (z : ℝ) : gaussianPDF 0 T z * radialDensity T z y =
      ENNReal.ofReal (y/(T:ℝ)) * gaussianPDF 0 T y := by
    simp only [gaussianPDF, gaussianPDFReal, radialDensity, sub_zero]
    change ENNReal.ofReal (c*Real.exp (-z^2/(2*(T:ℝ)))) *
      ENNReal.ofReal (y/(T:ℝ)*Real.exp (-(y^2-z^2)/(2*(T:ℝ)))) =
      ENNReal.ofReal (y/(T:ℝ)) * ENNReal.ofReal (c*Real.exp (-y^2/(2*(T:ℝ))))
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ c*Real.exp (-z^2/(2*(T:ℝ)))),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ y/(T:ℝ))]
    congr 1
    have hExp : -z^2/(2*(T:ℝ)) + -(y^2-z^2)/(2*(T:ℝ)) = -y^2/(2*(T:ℝ)) := by
      field_simp [hT'.ne']
      ring
    calc
      _ = y/(T:ℝ)*c*(Real.exp (-z^2/(2*(T:ℝ)))*Real.exp (-(y^2-z^2)/(2*(T:ℝ)))) := by ring
      _ = _ := by rw [← Real.exp_add, hExp]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioo (fun z _ => hId z),
    lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    show y-(-y) = 2*y by ring]
  calc
    _ = (ENNReal.ofReal (2*y) * ENNReal.ofReal (y/(T:ℝ))) * gaussianPDF 0 T y := by ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*y)]
      congr 2
      ring

/-- The exact entrance density of the radius at zero initial vector. -/
theorem gaussian_axial_radial_entrance (T : ℝ≥0) (hT : 0 < T) :
    ((gaussianReal 0 T).prod (expMeasure ((2*(T:ℝ))⁻¹))).map axialRadius =
      (volume.restrict (Ioi (0:ℝ))).withDensity
        (fun y => ENNReal.ofReal (2*y^2/(T:ℝ)) * gaussianPDF 0 T y) := by
  let f (y : ℝ) := ENNReal.ofReal (2*y^2/(T:ℝ)) * gaussianPDF 0 T y
  have hf : Measurable f := (show Measurable (fun y : ℝ => ENNReal.ofReal (2*y^2/(T:ℝ))) from
    by fun_prop).mul (measurable_gaussianPDF 0 T)
  apply Measure.ext_of_lintegral
  intro φ hφ
  rw [lintegral_map hφ measurable_axialRadius, axialRadius_lintegral T hT 0 φ hφ,
    lintegral_withDensity_eq_lintegral_mul _ hf hφ]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp only [Pi.mul_apply]
  rw [gaussian_axial_density_zero T hT y hy]

/-- The entrance law in the same literal three-coordinate source. -/
theorem gaussian_three_coordinate_radial_entrance (T : ℝ≥0) (hT : 0 < T) :
    ((gaussianReal 0 T).prod ((gaussianReal 0 T).prod (gaussianReal 0 T))).map
      (fun p : ℝ × (ℝ × ℝ) => Real.sqrt (p.1^2+(p.2.1^2+p.2.2^2))) =
      (volume.restrict (Ioi (0:ℝ))).withDensity
        (fun y => ENNReal.ofReal (2*y^2/(T:ℝ)) * gaussianPDF 0 T y) := by
  have hM : Measurable lateralSquare := by unfold lateralSquare; fun_prop
  change ((gaussianReal 0 T).prod ((gaussianReal 0 T).prod (gaussianReal 0 T))).map
    (axialRadius ∘ Prod.map id lateralSquare) = _
  rw [← Measure.map_map measurable_axialRadius (measurable_id.prodMap hM),
    ← Measure.map_prod_map _ _ measurable_id hM, Measure.map_id,
    gaussianPair_lateralSquare_eq_expMeasure T hT, gaussian_axial_radial_entrance T hT]

end WP.Probability.Wiener
