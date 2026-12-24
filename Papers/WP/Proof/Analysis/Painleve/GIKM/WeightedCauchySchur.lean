import Papers.WP.Proof.Analysis.Painleve.GIKM.CrossRayCauchyWeight
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! A weighted L² estimate for positive bounds on the original cross-arc Cauchy kernels. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Filter MeasureTheory
open scoped ENNReal

private lemma ennreal_square_half (a : ℝ≥0∞) : (a ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private lemma ennreal_half_square (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Weighted Cauchy–Schwarz for a positive kernel at a fixed target point. -/
theorem square_lintegral_schur_row {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {K w f : X → ℝ≥0∞} (hK : Measurable K) (hw : Measurable w) (hf : Measurable f)
    (hw₀ : ∀ᵐ x ∂μ, w x ≠ 0) (hw₁ : ∀ᵐ x ∂μ, w x ≠ ⊤) :
    (∫⁻ x, K x * f x ∂μ) ^ (2 : ℕ) ≤
      (∫⁻ x, K x * w x ∂μ) * (∫⁻ x, K x * (f x ^ (2 : ℕ) / w x) ∂μ) := by
  let A := fun x => K x * w x
  let B := fun x => K x * (f x ^ (2 : ℕ) / w x)
  have hA : Measurable A := hK.mul hw
  have hB : Measurable B := hK.mul ((hf.pow_const _).div hw)
  have hPoint : (fun x => A x ^ (1 / 2 : ℝ) * B x ^ (1 / 2 : ℝ)) =ᵐ[μ]
      fun x => K x * f x := by
    filter_upwards [hw₀, hw₁] with x hx₀ hx₁
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have hProduct : A x * B x = (K x * f x) ^ (2 : ℕ) := calc
      _ = (K x * f x) ^ (2 : ℕ) * (w x * (w x)⁻¹) := by
        dsimp [A, B]
        rw [div_eq_mul_inv, mul_pow, pow_two (K x)]
        ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hx₀ hx₁, mul_one]
    rw [hProduct, ennreal_square_half]
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ) hA.aemeasurable hB.aemeasurable
    (p := (1 / 2 : ℝ)) (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rw [lintegral_congr_ae hPoint] at h
  calc
    _ ≤ ((∫⁻ x, A x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, B x ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) :=
      pow_le_pow_left' h 2
    _ = _ := by rw [mul_pow, ennreal_half_square, ennreal_half_square]

/-- Two weighted first integrals give a square-integral bound by the product
of their constants. Both kernels and weights are measured on the stated carriers. -/
theorem lintegral_square_schur {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {K : X × Y → ℝ≥0∞} {wX : X → ℝ≥0∞} {wY f : Y → ℝ≥0∞}
    (hK : Measurable K) (hX : Measurable wX) (hY : Measurable wY) (hf : Measurable f)
    (hY₀ : ∀ᵐ y ∂ν, wY y ≠ 0) (hY₁ : ∀ᵐ y ∂ν, wY y ≠ ⊤)
    {R C : ℝ≥0∞}
    (hRow : ∀ᵐ x ∂μ, (∫⁻ y, K (x, y) * wY y ∂ν) ≤ R * wX x)
    (hCol : ∀ᵐ y ∂ν, (∫⁻ x, wX x * K (x, y) ∂μ) ≤ C * wY y) :
    (∫⁻ x, (∫⁻ y, K (x, y) * f y ∂ν) ^ (2 : ℕ) ∂μ) ≤
      (R * C) * ∫⁻ y, f y ^ (2 : ℕ) ∂ν := by
  let F := fun z : X × Y => wX z.1 * K z * (f z.2 ^ (2 : ℕ) / wY z.2)
  have hF : Measurable F := (hX.comp measurable_fst).mul hK |>.mul
    (((hf.pow_const _).div hY).comp measurable_snd)
  calc
    _ ≤ ∫⁻ x, R * (∫⁻ y, F (x, y) ∂ν) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hRow] with x hx
      have hKx : Measurable (fun y => K (x, y)) := hK.comp (measurable_const.prodMk measurable_id)
      apply (square_lintegral_schur_row ν hKx hY hf hY₀ hY₁).trans
      have hMeas : Measurable (fun y => K (x, y) * (f y ^ (2 : ℕ) / wY y)) :=
        hKx.mul ((hf.pow_const _).div hY)
      simp only [F, mul_assoc]
      rw [lintegral_const_mul _ hMeas, ← mul_assoc]
      gcongr
    _ = R * ∫⁻ y, ∫⁻ x, F (x, y) ∂μ ∂ν := by
      rw [lintegral_const_mul _ (hF.lintegral_prod_right'), ← lintegral_prod _ hF.aemeasurable,
        lintegral_prod_symm' _ hF]
    _ ≤ R * (C * ∫⁻ y, f y ^ (2 : ℕ) ∂ν) := by
      gcongr
      rw [← lintegral_const_mul _ (hf.pow_const (2 : ℕ))]
      apply lintegral_mono_ae
      filter_upwards [hCol, hY₀, hY₁] with y hy h₀ h₁
      have hKy : Measurable (fun x => K (x, y)) := hK.comp (measurable_id.prodMk measurable_const)
      have hMeas : Measurable (fun x => wX x * K (x, y)) := hX.mul hKy
      simp only [F]
      rw [lintegral_mul_const _ hMeas]
      calc
        _ ≤ (C * wY y) * (f y ^ (2 : ℕ) / wY y) := by gcongr
        _ = C * (f y ^ (2 : ℕ) * (wY y * (wY y)⁻¹)) := by
          rw [div_eq_mul_inv]
          ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel h₀ h₁, mul_one]
    _ = _ := by rw [mul_assoc]

open Complex Set

private def crossRayNorm (v w : ℂ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ‖((p.1 : ℂ) * v - (p.2 : ℂ) * w)⁻¹‖ₑ

private def halfRayWeight (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt s)⁻¹

private lemma measurable_crossRayNorm (v w : ℂ) : Measurable (crossRayNorm v w) := by
  unfold crossRayNorm
  fun_prop

private lemma measurable_halfRayWeight : Measurable halfRayWeight := by
  unfold halfRayWeight
  fun_prop

private lemma crossRayNorm_row {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : v ≠ w) {s : ℝ} (hs : 0 < s) :
    (∫⁻ t in Ioi 0, crossRayNorm v w (s, t) * halfRayWeight t) ≤
      ENNReal.ofReal (2 * Real.pi / ‖v - w‖) * halfRayWeight s := by
  obtain ⟨hint, hbound⟩ := cross_ray_cauchy_weight_integrable_and_bound hv hw hvw hs
  have hNN (t : ℝ) : 0 ≤ ‖((s : ℂ) * v - (t : ℂ) * w)⁻¹‖ * (Real.sqrt t)⁻¹ :=
    mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  calc
    _ = ENNReal.ofReal (∫ (t : ℝ) in Ioi 0, ‖((s : ℂ) * v - (t : ℂ) * w)⁻¹‖ * (Real.sqrt t)⁻¹) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hNN)]
      apply lintegral_congr
      intro t
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
      rfl
    _ ≤ ENNReal.ofReal ((2 * Real.pi / ‖v - w‖) * (Real.sqrt s)⁻¹) :=
      ENNReal.ofReal_le_ofReal hbound
    _ = _ := ENNReal.ofReal_mul (by positivity)

private lemma crossRayNorm_integral_square_bound {v w : ℂ}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : v ≠ w)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s in Ioi 0, (∫⁻ t in Ioi 0, crossRayNorm v w (s, t) * f t) ^ (2 : ℕ)) ≤
      ENNReal.ofReal (2 * Real.pi / ‖v - w‖) ^ (2 : ℕ) *
        ∫⁻ t in Ioi 0, f t ^ (2 : ℕ) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let C := ENNReal.ofReal (2 * Real.pi / ‖v - w‖)
  have hm := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
  have h₀ : ∀ᵐ t ∂μ, halfRayWeight t ≠ 0 := by
    filter_upwards [hm] with t ht
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr ht))).ne'
  have h₁ : ∀ᵐ t ∂μ, halfRayWeight t ≠ ⊤ := .of_forall fun _ => ENNReal.ofReal_ne_top
  have hCol : ∀ᵐ t ∂μ, (∫⁻ s, halfRayWeight s * crossRayNorm v w (s, t) ∂μ) ≤
      C * halfRayWeight t := by
    filter_upwards [hm] with t ht
    have hk (s : ℝ) : halfRayWeight s * crossRayNorm v w (s, t) =
        crossRayNorm w v (t, s) * halfRayWeight s := by
      unfold crossRayNorm
      rw [mul_comm]
      congr 1
      rw [← ofReal_norm, ← ofReal_norm, norm_inv, norm_inv, norm_sub_rev]
    simpa only [hk, C, norm_sub_rev w v] using crossRayNorm_row hw hv hvw.symm ht
  have hBound := lintegral_square_schur μ μ (measurable_crossRayNorm v w)
    measurable_halfRayWeight measurable_halfRayWeight hf h₀ h₁
    (hm.mono (fun _ ht => crossRayNorm_row hv hw hvw ht)) hCol
  simpa only [pow_two, C, μ] using hBound

/-- A kernel bounded by the Carleman kernel has the same L² estimate. -/
theorem carleman_dominated_lintegral_square_bound {K : ℝ × ℝ → ℝ≥0∞} {C : ℝ}
    (hC : 0 ≤ C) {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hK : ∀ s t : ℝ, 0 < s → 0 < t → K (s, t) ≤ ENNReal.ofReal (C / (s + t))) :
    (∫⁻ s : ℝ in Ioi 0, (∫⁻ t : ℝ in Ioi 0, K (s, t) * f t) ^ (2 : ℕ)) ≤
      ENNReal.ofReal (C * Real.pi) ^ (2 : ℕ) * ∫⁻ t : ℝ in Ioi 0, f t ^ (2 : ℕ) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let R := crossRayNorm (1 : ℂ) (-1)
  have hDom (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
      K (s, t) ≤ ENNReal.ofReal C * R (s, t) := by
    apply (hK s t hs ht).trans_eq
    have hDen : ((s : ℂ) * 1 - (t : ℂ) * (-1)) = ((s + t : ℝ) : ℂ) := by
      push_cast
      ring
    rw [div_eq_mul_inv, ENNReal.ofReal_mul hC]
    congr 1
    dsimp only [R, crossRayNorm]
    rw [hDen, ← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (add_pos hs ht)]
  have hRaw := crossRayNorm_integral_square_bound (v := 1) (w := -1) (by simp) (by simp)
    (by norm_num) hf
  have hFactor : 2 * Real.pi / ‖(1 : ℂ) - (-1)‖ = Real.pi := by norm_num
  rw [hFactor] at hRaw
  have hPos := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))
  change (∫⁻ s, (∫⁻ t, K (s, t) * f t ∂μ) ^ (2 : ℕ) ∂μ) ≤ _
  calc
    _ ≤ ∫⁻ s, (ENNReal.ofReal C * (∫⁻ t, R (s, t) * f t ∂μ)) ^ (2 : ℕ) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hPos] with s hs
      apply pow_le_pow_left' _ 2
      have hRow : Measurable (fun t => R (s, t) * f t) :=
        ((measurable_crossRayNorm 1 (-1)).comp (measurable_const.prodMk measurable_id)).mul hf
      rw [← lintegral_const_mul _ hRow]
      apply lintegral_mono_ae
      filter_upwards [hPos] with t ht
      rw [← mul_assoc]
      gcongr <;> exact hDom s t hs ht
    _ = ENNReal.ofReal C ^ (2 : ℕ) * ∫⁻ s, (∫⁻ t, R (s, t) * f t ∂μ) ^ (2 : ℕ) ∂μ := by
      simp_rw [mul_pow]
      have hProduct : Measurable (fun p : ℝ × ℝ => R p * f p.2) :=
        (measurable_crossRayNorm 1 (-1)).mul (hf.comp measurable_snd)
      have hMeas : Measurable (fun s => ∫⁻ t, R (s, t) * f t ∂μ) :=
        hProduct.lintegral_prod_right'
      rw [lintegral_const_mul _ (hMeas.pow_const (2 : ℕ))]
    _ ≤ ENNReal.ofReal C ^ (2 : ℕ) *
        (ENNReal.ofReal Real.pi ^ (2 : ℕ) * ∫⁻ t, f t ^ (2 : ℕ) ∂μ) := by
      gcongr
    _ = _ := by rw [← mul_assoc, ← mul_pow, ENNReal.ofReal_mul hC]

/-- The literal Cauchy integral from one ray to a distinct ray satisfies
the squared L² bound with the same explicit half-angle constant. -/
theorem cross_ray_cauchy_lintegral_square_bound {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : v ≠ w) {f : ℝ → ℂ} (hf : Measurable f) :
    (∫⁻ (s : ℝ) in Ioi 0, ‖∫ (t : ℝ) in Ioi 0, ((s : ℂ) * v - (t : ℂ) * w)⁻¹ * f t‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal (2 * Real.pi / ‖v - w‖) ^ (2 : ℕ) *
        ∫⁻ t in Ioi 0, ‖f t‖ₑ ^ (2 : ℕ) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  calc
    _ ≤ ∫⁻ s, (∫⁻ t, crossRayNorm v w (s, t) * ‖f t‖ₑ ∂μ) ^ (2 : ℕ) ∂μ := by
      apply lintegral_mono
      intro s
      apply pow_le_pow_left' _ 2
      simpa only [crossRayNorm, enorm_mul] using
        enorm_integral_le_lintegral_enorm (μ := μ)
          (fun t => ((s : ℂ) * v - (t : ℂ) * w)⁻¹ * f t)
    _ ≤ _ := crossRayNorm_integral_square_bound hv hw hvw hf.enorm

/-- The actual integral is defined almost everywhere on the receiving ray,
has an L² representative, and has the stated operator bound. -/
theorem cross_ray_cauchy_memLp {v w : ℂ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : v ≠ w) {f : ℝ → ℂ} (hf : Measurable f)
    (hf₂ : MemLp f 2 (volume.restrict (Ioi 0))) :
    let μ : Measure ℝ := volume.restrict (Ioi 0)
    let F := fun s t : ℝ => ((s : ℂ) * v - (t : ℂ) * w)⁻¹ * f t
    let g := fun s => ∫ t, F s t ∂μ
    (∀ᵐ s ∂μ, Integrable (F s) μ) ∧
      MemLp g 2 μ ∧
      eLpNorm g 2 μ ≤ ENNReal.ofReal (2 * Real.pi / ‖v - w‖) * eLpNorm f 2 μ := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F := fun s t : ℝ => ((s : ℂ) * v - (t : ℂ) * w)⁻¹ * f t
  let g := fun s => ∫ t, F s t ∂μ
  let C := ENNReal.ofReal (2 * Real.pi / ‖v - w‖)
  have hF : Measurable (Function.uncurry F) := by
    dsimp [Function.uncurry, F]
    fun_prop
  have hg : StronglyMeasurable g := hF.stronglyMeasurable.integral_prod_right'
  have hfin : (∫⁻ t, ‖f t‖ₑ ^ (2 : ℕ) ∂μ) < ⊤ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num) hf₂.eLpNorm_lt_top
    simpa only [ENNReal.toReal_ofNat, show ∀ z : ℝ≥0∞, z ^ (2 : ℝ) = z ^ (2 : ℕ) from
      fun z => ENNReal.rpow_natCast z 2] using h
  have hPositive : (∫⁻ s, (∫⁻ t, ‖F s t‖ₑ ∂μ) ^ (2 : ℕ) ∂μ) < ⊤ := by
    have h := crossRayNorm_integral_square_bound hv hw hvw hf.enorm
    simp only [crossRayNorm, ← enorm_mul] at h
    exact h.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hfin)
  have hInt : ∀ᵐ s ∂μ, Integrable (F s) μ := by
    have hMeas : Measurable (fun s => ∫⁻ t, ‖F s t‖ₑ ∂μ) := hF.enorm.lintegral_prod_right'
    filter_upwards [ae_lt_top (hMeas.pow_const (2 : ℕ)) hPositive.ne] with s hs
    have hm : Measurable (F s) := by
      dsimp [F]
      fun_prop
    have hFinite : (∫⁻ t, ‖F s t‖ₑ ∂μ) < ⊤ := by
      contrapose! hs
      rw [top_le_iff.mp hs]
      simp
    exact ⟨hm.aestronglyMeasurable, hFinite⟩
  have hNorm (b : ℝ → ℂ) (hb : AEStronglyMeasurable b μ) :
      eLpNorm b 2 μ = (∫⁻ t, ‖b t‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hb]
    simp only [ENNReal.toReal_ofNat, show ∀ z : ℝ≥0∞, z ^ (2 : ℝ) = z ^ (2 : ℕ) from
      fun z => ENNReal.rpow_natCast z 2]
  have hLe : eLpNorm g 2 μ ≤ C * eLpNorm f 2 μ := by
    rw [hNorm g hg.aestronglyMeasurable, hNorm f hf₂.aestronglyMeasurable]
    have h : (∫⁻ s, ‖g s‖ₑ ^ (2 : ℕ) ∂μ) ≤ C ^ (2 : ℕ) * ∫⁻ t, ‖f t‖ₑ ^ (2 : ℕ) ∂μ :=
      cross_ray_cauchy_lintegral_square_bound hv hw hvw hf
    have hpow := ENNReal.rpow_le_rpow h (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ennreal_square_half] at hpow
  have hgMem : MemLp g 2 μ :=
    hLe.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₂.eLpNorm_lt_top)
  change (∀ᵐ s ∂μ, Integrable (F s) μ) ∧ MemLp g 2 μ ∧ eLpNorm g 2 μ ≤ C * eLpNorm f 2 μ
  exact And.intro hInt (And.intro hgMem hLe)

end WP.Analysis.PainleveCauchyActual
