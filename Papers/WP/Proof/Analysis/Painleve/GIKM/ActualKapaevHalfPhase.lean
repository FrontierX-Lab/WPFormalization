import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleAiryCrossL2
import Mathlib.MeasureTheory.Function.L2Space

/-! The original phase factors split into two square-integrable contour weights. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set

/-- The analytic half of the literal exterior jump exponential. -/
def kapaevExteriorHalfPhase (a ε r : ℝ) : ℂ :=
  Complex.exp (-kapaevG a (kapaevAiryScaledLeftRay a ε r))

/-- The analytic half of the literal saddle jump exponential. -/
def kapaevSaddleHalfPhase (a q : ℝ) : ℂ := Complex.exp (kapaevG a (saddleContour a q))

/-- The exterior jump retains exactly its original complex exponential. -/
theorem kapaevExteriorHalfPhase_sq (a ε r : ℝ) :
    kapaevExteriorHalfPhase a ε r ^ 2 =
      Complex.exp (-2 * kapaevG a (kapaevAiryScaledLeftRay a ε r)) := by
  rw [kapaevExteriorHalfPhase, pow_two, ← Complex.exp_add]
  congr 1
  ring

/-- The saddle jump retains exactly its original complex exponential. -/
theorem kapaevSaddleHalfPhase_sq (a q : ℝ) :
    kapaevSaddleHalfPhase a q ^ 2 = saddleJumpExponential a q := by
  rw [kapaevSaddleHalfPhase, saddleJumpExponential, pow_two, ← Complex.exp_add, two_mul]

private lemma real_exp_sq (t : ℝ) : Real.exp t ^ 2 = Real.exp (2 * t) := by
  rw [pow_two, ← Real.exp_add, two_mul]

/-- The exterior half-phase has uniform exponential decay in the original physical radius. -/
theorem norm_kapaevExteriorHalfPhase_le {a ε r : ℝ} (ha : 0 < a) (hε : ε ^ 2 = 1)
    (hr : 0 ≤ r) (hTail : 1 ≤ a * r) :
    ‖kapaevExteriorHalfPhase a ε r‖ ≤ Real.exp (-4 * a) * Real.exp (-(2 / 5 : ℝ) * (a * r)) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← norm_pow, kapaevExteriorHalfPhase_sq, kapaevAiryScaledLeftRay_eq ha hr, mul_pow]
  have h := norm_kapaevAiryLeftRay_exponential_le ha.le hε (Real.one_le_sqrt.mpr hTail)
  rw [Real.sq_sqrt (mul_nonneg ha.le hr)] at h
  refine h.trans_eq ?_
  simp only [real_exp_sq]
  congr 2 <;> ring

/-- The saddle half-phase retains the true mixed-scale Gaussian. -/
theorem norm_kapaevSaddleHalfPhase_le {a : ℝ} (ha : 0 < a) (q : ℝ) :
    ‖kapaevSaddleHalfPhase a q‖ ≤ Real.exp (-(24 / 5 : ℝ) * saddleScale a) *
      Real.exp (-(144 / 5 : ℝ) * saddleScale a * q ^ 2) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← norm_pow, kapaevSaddleHalfPhase_sq, mul_pow]
  refine (norm_saddleJumpExponential_le ha q).trans_eq ?_
  simp only [real_exp_sq]
  congr 2 <;> ring

private lemma one_add_abs_mul_gaussian_le {b : ℝ} (hb : 1 ≤ b) (q : ℝ) :
    (1 + |q|) * Real.exp (-(b * q ^ 2)) ≤ 2 := by
  have hbq : 0 ≤ b * q ^ 2 := mul_nonneg (by linarith only [hb]) (sq_nonneg _)
  by_cases hq : |q| ≤ 1
  · calc
      _ ≤ (1 + |q|) * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hbq)) (by positivity)
      _ ≤ 2 := by linarith only [hq]
  · have hq₁ : 1 ≤ |q| := (lt_of_not_ge hq).le
    have hSq : |q| ≤ q ^ 2 := by
      simpa only [one_mul, ← pow_two, sq_abs] using mul_le_mul_of_nonneg_right hq₁ (abs_nonneg q)
    have hRate : q ^ 2 ≤ b * q ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hb
    have hPow : 1 + |q| ≤ Real.exp (b * q ^ 2) :=
      (by linarith only [hSq, hRate] : 1 + |q| ≤ b * q ^ 2 + 1).trans (Real.add_one_le_exp _)
    rw [Real.exp_neg]
    calc
      _ ≤ Real.exp (b * q ^ 2) * (Real.exp (b * q ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_right hPow (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
      _ ≤ 2 := by norm_num

/-- The remaining saddle tangent growth is absorbed by its original half Gaussian. -/
theorem norm_kapaevSaddleHalfPhase_one_add_abs_le {a : ℝ} (ha : 1 ≤ a) (q : ℝ) :
    (1 + |q|) * ‖kapaevSaddleHalfPhase a q‖ ≤
      2 * Real.exp (-(24 / 5 : ℝ) * saddleScale a) := by
  have hA : 0 < a := by linarith only [ha]
  let b := (144 / 5 : ℝ) * saddleScale a
  have hs : 1 ≤ saddleScale a := by
    rw [← saddleWidth_sq hA]
    exact one_le_pow₀ (ha.trans (saddleWidth_ge ha))
  have hb : 1 ≤ b := by dsimp only [b]; linarith only [hs]
  let E := Real.exp (-(24 / 5 : ℝ) * saddleScale a)
  calc
    _ ≤ (1 + |q|) * (E * Real.exp (-(b * q ^ 2))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (norm_kapaevSaddleHalfPhase_le hA q).trans_eq
        (congrArg (fun t => E * Real.exp t) (by dsimp only [b]; ring))
    _ = ((1 + |q|) * Real.exp (-(b * q ^ 2))) * E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (one_add_abs_mul_gaussian_le hb q) (Real.exp_pos _).le

/-- After absorbing the linear tangent growth, the half phase retains a Gaussian of width 1/a. -/
theorem norm_kapaevSaddleHalfPhase_one_add_abs_gaussian_le {a : ℝ} (ha : 1 ≤ a) (q : ℝ) :
    (1 + |q|) * ‖kapaevSaddleHalfPhase a q‖ ≤
      2 * Real.exp (-(24 / 5 : ℝ) * saddleScale a) * Real.exp (-(a ^ 2 * q ^ 2)) := by
  have hA := zero_lt_one.trans_le ha
  have hS : a ^ 2 ≤ saddleScale a := by
    unfold saddleScale
    exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_sqrt.mpr (by linarith only [ha]))
  let b := (144 / 5 : ℝ) * saddleScale a - a ^ 2
  have hb : 1 ≤ b := by
    have hOne : 1 ≤ a ^ 2 := one_le_pow₀ ha
    dsimp only [b]
    linarith only [hOne, hS]
  let E := Real.exp (-(24 / 5 : ℝ) * saddleScale a)
  calc
    _ ≤ (1 + |q|) * (E * Real.exp (-(144 / 5 : ℝ) * saddleScale a * q ^ 2)) :=
      mul_le_mul_of_nonneg_left (norm_kapaevSaddleHalfPhase_le hA q) (by positivity)
    _ = ((1 + |q|) * Real.exp (-(b * q ^ 2))) *
        (E * Real.exp (-(a ^ 2 * q ^ 2))) := by
      rw [show -(144 / 5 : ℝ) * saddleScale a * q ^ 2 =
        -(b * q ^ 2) + -(a ^ 2 * q ^ 2) by dsimp only [b]; ring, Real.exp_add]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (one_add_abs_mul_gaussian_le hb q)
      (by positivity)).trans_eq (by ring)

/-- The original exterior half-phase is square-integrable on the whole outgoing ray. -/
theorem kapaevExteriorHalfPhase_memLp {a ε ρ : ℝ} (ha : 1 ≤ a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (hTail : 1 ≤ a * ρ) :
    MemLp (fun s : ℝ => kapaevExteriorHalfPhase a ε (ρ + s)) 2 (volume.restrict (Ioi 0)) := by
  have hA : 0 < a := by linarith only [ha]
  have hF : Measurable (fun s : ℝ => kapaevExteriorHalfPhase a ε (ρ + s)) := by
    unfold kapaevExteriorHalfPhase kapaevG kapaevAiryScaledLeftRay
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr
  have hM := (integrableOn_exp_mul_Ioi (a := (-(4 / 5) : ℝ)) (by norm_num) 0).const_mul
    (Real.exp (-4 * a) ^ 2)
  apply hM.mono' ((hF.norm.pow_const (2 : ℕ)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
  have hs₀ : 0 < s := hs
  have hR : 0 ≤ ρ + s := (add_pos hρ hs₀).le
  have hRad : a * ρ ≤ a * (ρ + s) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs₀.le) hA.le
  have hRad' : s ≤ a * (ρ + s) := calc
    _ ≤ a * s := le_mul_of_one_le_left hs₀.le ha
    _ ≤ _ := by nlinarith only [mul_nonneg hA.le hρ.le]
  have hExp : Real.exp (-(2 / 5 : ℝ) * (a * (ρ + s))) ≤ Real.exp (-(2 / 5 : ℝ) * s) :=
    Real.exp_le_exp.mpr (by linarith only [hRad'])
  have h := (norm_kapaevExteriorHalfPhase_le hA hε hR (hTail.trans hRad)).trans
    (mul_le_mul_of_nonneg_left hExp (Real.exp_pos _).le)
  change ‖‖kapaevExteriorHalfPhase a ε (ρ + s)‖ ^ 2‖ ≤ _
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
  rw [mul_pow, real_exp_sq (-(2 / 5 : ℝ) * s)]
  congr 2
  ring

/-- The original saddle half-phase is square-integrable on the whole saddle. -/
theorem kapaevSaddleHalfPhase_memLp {a : ℝ} (ha : 0 < a) :
    MemLp (kapaevSaddleHalfPhase a) 2 volume := by
  have hF : Measurable (kapaevSaddleHalfPhase a) := by
    have hS := (saddleContour_continuous a).measurable
    unfold kapaevSaddleHalfPhase kapaevG
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr
  let k : ℝ := (288 / 5) * saddleScale a
  have hk : 0 < k := by dsimp only [k]; positivity [saddleScale_pos ha]
  have hm := (integrable_exp_neg_mul_sq hk).const_mul (Real.exp (-(24 / 5 : ℝ) * saddleScale a) ^ 2)
  apply hm.mono' ((hF.norm.pow_const (2 : ℕ)).aestronglyMeasurable)
  exact .of_forall fun q => by
    change ‖‖kapaevSaddleHalfPhase a q‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_kapaevSaddleHalfPhase_le ha q) 2).trans_eq ?_
    rw [mul_pow, real_exp_sq (-(144 / 5 : ℝ) * saddleScale a * q ^ 2)]
    congr 2
    dsimp only [k]
    ring

/-- The square-integrable exterior half phase in the original excess-radius coordinate. -/
def kapaevExteriorHalfPhaseDensity {a ε ρ : ℝ} (ha : 1 ≤ a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (hTail : 1 ≤ a * ρ) : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (kapaevExteriorHalfPhase_memLp ha hε hρ hTail).toLp _

/-- The original representative of the exterior half-phase density. -/
theorem kapaevExteriorHalfPhaseDensity_ae {a ε ρ : ℝ} (ha : 1 ≤ a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (hTail : 1 ≤ a * ρ) :
    (kapaevExteriorHalfPhaseDensity ha hε hρ hTail : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      fun s => kapaevExteriorHalfPhase a ε (ρ + s) :=
  (kapaevExteriorHalfPhase_memLp ha hε hρ hTail).coeFn_toLp

/-- The original exterior half-phase multipliers have norm at most one. -/
theorem norm_kapaevExteriorHalfPhaseDensity_le_one {a ε ρ : ℝ} (ha : 1 ≤ a) (hε : ε ^ 2 = 1)
    (hρ : 0 < ρ) (hTail : 1 ≤ a * ρ) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ‖kapaevExteriorHalfPhaseDensity ha hε hρ hTail s‖ ≤ 1 := by
  have ha₀ : 0 < a := by linarith only [ha]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi,
    kapaevExteriorHalfPhaseDensity_ae ha hε hρ hTail] with s hs he
  have hs₀ : 0 < s := hs
  have hr : 0 ≤ ρ + s := by positivity
  have hT := hTail.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs₀.le) ha₀.le)
  rw [he]
  refine (norm_kapaevExteriorHalfPhase_le ha₀ hε hr hT).trans ?_
  rw [← Real.exp_add, Real.exp_le_one_iff]
  nlinarith only [ha₀, mul_nonneg ha₀.le hr]

/-- The square-integrable original saddle half phase. -/
def kapaevSaddleHalfPhaseDensity {a : ℝ} (ha : 0 < a) : Lp ℂ 2 (volume : Measure ℝ) :=
  (kapaevSaddleHalfPhase_memLp ha).toLp _

/-- The original representative of the saddle half-phase density. -/
theorem kapaevSaddleHalfPhaseDensity_ae {a : ℝ} (ha : 0 < a) :
    (kapaevSaddleHalfPhaseDensity ha : ℝ → ℂ) =ᵐ[(volume : Measure ℝ)] kapaevSaddleHalfPhase a :=
  (kapaevSaddleHalfPhase_memLp ha).coeFn_toLp

/-- The original saddle half-phase multipliers have norm at most one. -/
theorem norm_kapaevSaddleHalfPhaseDensity_le_one {a : ℝ} (ha : 0 < a) :
    ∀ᵐ q ∂(volume : Measure ℝ), ‖kapaevSaddleHalfPhaseDensity ha q‖ ≤ 1 := by
  filter_upwards [kapaevSaddleHalfPhaseDensity_ae ha] with q hq
  have hs := saddleScale_pos ha
  rw [hq]
  refine (norm_kapaevSaddleHalfPhase_le ha q).trans ?_
  rw [← Real.exp_add, Real.exp_le_one_iff]
  nlinarith only [hs, mul_nonneg hs.le (sq_nonneg q)]

end WP.Analysis.PainleveKapaevSaddleActual
