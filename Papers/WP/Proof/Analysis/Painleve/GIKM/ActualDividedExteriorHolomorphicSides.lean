import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedExteriorAdditiveJump

/-! The exterior affine charts preserve the orientation of the two physical rays. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set Matrix PainleveKapaevActual
open scoped Topology Matrix.Norms.Elementwise

/-- Physical direction in the horizontal radial parameter of the original exterior arms. -/
def actualExteriorDirection (upper : Bool) : ℂ :=
  ⟨-1, (if upper then 1 else -1 : ℝ) * Real.sqrt 3⟩

/-- The genuine affine continuation of the original exterior ray. -/
def actualExteriorHolomorphicChart (a : ℝ) (upper : Bool) (w : ℂ) : ℂ :=
  actualExteriorDirection upper * w - 2 * (a : ℂ)

/-- The exact affine inverse in the literal exterior radial parameter. -/
def actualExteriorHolomorphicInverse (a : ℝ) (upper : Bool) (z : ℂ) : ℂ :=
  (z + 2 * (a : ℂ)) / actualExteriorDirection upper

theorem actualExteriorDirection_ne_zero (upper : Bool) : actualExteriorDirection upper ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  norm_num [actualExteriorDirection] at h'

theorem norm_actualExteriorDirection (upper : Bool) : ‖actualExteriorDirection upper‖ = 2 := by
  have hD : ‖actualExteriorDirection upper‖ ^ 2 = 4 := by
    rw [Complex.sq_norm]
    cases upper <;> norm_num [actualExteriorDirection, Complex.normSq_apply]
  nlinarith [norm_nonneg (actualExteriorDirection upper)]

theorem actualExteriorHolomorphicChart_analytic (a : ℝ) (upper : Bool) (w : ℂ) :
    AnalyticAt ℂ (actualExteriorHolomorphicChart a upper) w :=
  (analyticAt_const.mul analyticAt_id).sub analyticAt_const

theorem actualExteriorHolomorphicInverse_analytic (a : ℝ) (upper : Bool) (z : ℂ) :
    AnalyticAt ℂ (actualExteriorHolomorphicInverse a upper) z :=
  (analyticAt_id.add analyticAt_const).div analyticAt_const (actualExteriorDirection_ne_zero upper)

@[simp] theorem actualExteriorHolomorphicChart_inverse (a : ℝ) (upper : Bool) (z : ℂ) :
    actualExteriorHolomorphicChart a upper (actualExteriorHolomorphicInverse a upper z) = z := by
  unfold actualExteriorHolomorphicChart actualExteriorHolomorphicInverse
  rw [mul_comm,div_mul_cancel₀ _ (actualExteriorDirection_ne_zero upper),add_sub_cancel_right]

@[simp] theorem actualExteriorHolomorphicInverse_chart (a : ℝ) (upper : Bool) (w : ℂ) :
    actualExteriorHolomorphicInverse a upper (actualExteriorHolomorphicChart a upper w) = w := by
  unfold actualExteriorHolomorphicChart actualExteriorHolomorphicInverse
  rw [sub_add_cancel,mul_comm,mul_div_cancel_right₀ _ (actualExteriorDirection_ne_zero upper)]

theorem actualExteriorHolomorphicChart_real (a t : ℝ) (upper : Bool) :
    actualExteriorHolomorphicChart a upper (t : ℂ) =
      if upper then kapaevPhysicalUpperRay a t else kapaevPhysicalLowerRay a t := by
  cases upper <;> apply Complex.ext <;>
    norm_num [actualExteriorHolomorphicChart,actualExteriorDirection,kapaevPhysicalUpperRay,
      kapaevPhysicalLowerRay,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] <;> ring

private theorem divided_exterior_eq_sector {a ρ : ℝ} (ha : 0 < a) (x : ℂ)
    {j : Fin 5} {z : ℂ} (hs : z ∈ kapaevDeformedSpectralSector a j)
    (hr : a*ρ < ‖z+2*(a : ℂ)‖) :
    actualKapaevDeformedCorrection a ρ x z = actualDividedSaddleBranch a x (kapaevDeformedFrameIndex j) z := by
  rw [actualKapaevDeformedCorrection,actualDividedSaddleBranch,
    kapaevFiveComponentParametrix_eq_bare hr.le,actualDeformedSpectralFrame_eq ha x hs]

set_option maxHeartbeats 700000 in
-- The exact sector indices follow from the two affine coordinate identities.
/-- The upper and lower holomorphic sides of either exterior ray use the
original positively oriented additive jump in the physical spectral model. -/
theorem eventually_actualDividedExterior_eq_holomorphic_sides {a ρ q : ℝ}
    (h : KapaevMixedContourScale a ρ) (hq : a*ρ/2 < q) (x : ℂ) (upper : Bool) :
    let φ := actualExteriorHolomorphicChart a upper
    ∀ᶠ w in 𝓝 (q : ℂ),
      (0 < w.im → actualKapaevDeformedCorrection a ρ x (φ w) =
        actualDividedSaddleBranch a x (if upper then -2 else 2) (φ w)) ∧
      (w.im < 0 → actualKapaevDeformedCorrection a ρ x (φ w) =
        actualDividedSaddleBranch a x (if upper then -1 else 3) (φ w)) := by
  let φ := actualExteriorHolomorphicChart a upper
  have ha := h.positiveScale
  have hq₀ : 0 < q := (half_pos (mul_pos ha h.positiveRadius)).trans hq
  have hφ : Continuous φ := by unfold φ actualExteriorHolomorphicChart; fun_prop
  have hOutside₀ : a*ρ < ‖φ (q : ℂ)+2*(a : ℂ)‖ := by
    change a*ρ < ‖actualExteriorDirection upper * (q : ℂ) - 2*(a : ℂ) + 2*(a : ℂ)‖
    rw [sub_add_cancel,norm_mul,norm_actualExteriorDirection,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq₀]
    linarith
  have hOutside : ∀ᶠ w in 𝓝 (q : ℂ), a*ρ < ‖φ w+2*(a : ℂ)‖ :=
    ((hφ.add continuous_const).norm.continuousAt).eventually_const_lt hOutside₀
  have hR₀ : (φ (q : ℂ)).re < a := by
    rw [show φ (q : ℂ) = actualExteriorHolomorphicChart a upper (q : ℂ) from rfl,
      actualExteriorHolomorphicChart_real]
    cases upper <;> norm_num [kapaevPhysicalUpperRay,kapaevPhysicalLowerRay] <;> linarith
  have hR : ∀ᶠ w in 𝓝 (q : ℂ), (φ w).re < a :=
    (continuous_re.comp hφ).continuousAt.eventually_lt_const hR₀
  let s : ℝ := Real.sqrt 3
  have hsq : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have hIm₀ : 0 < (if upper then 1 else -1 : ℝ) * (φ (q : ℂ)).im := by
    rw [show φ (q : ℂ) = actualExteriorHolomorphicChart a upper (q : ℂ) from rfl,
      actualExteriorHolomorphicChart_real]
    cases upper <;> simp [kapaevPhysicalUpperRay, kapaevPhysicalLowerRay, hq₀]
  have hIm : ∀ᶠ w in 𝓝 (q : ℂ), 0 < (if upper then 1 else -1 : ℝ) * (φ w).im :=
    (continuous_const.mul (continuous_im.comp hφ)).continuousAt.eventually_const_lt hIm₀
  filter_upwards [hOutside,hR,hIm] with w hw hRw hIw
  have hM : φ w ∈ saddleMinusSide a := fun t _ => hRw.trans_le (saddleContour_re_lower ha t)
  cases upper
  · have hi : (φ w).im < 0 := by simpa using hIw
    have hL : s*((φ w).re + 2*a) - (φ w).im = 4*w.im := by
      change s*((actualExteriorHolomorphicChart a false w).re + 2*a) - _ = _
      dsimp only [φ,actualExteriorHolomorphicChart,actualExteriorDirection]
      have hE := congrArg (fun r : ℝ => r * w.im) hsq
      norm_num [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, s]
      nlinarith [hE]
    constructor
    · intro hs₀
      exact divided_exterior_eq_sector ha x (j := 4)
        (show φ w ∈ saddleMinusSide a ∩ {z | z.im < 0 ∧ 0 < s*(z.re+2*a)-z.im} from
          ⟨hM,hi,by rw [hL]; linarith⟩) hw
    · intro hs₀
      exact divided_exterior_eq_sector ha x (j := 3)
        (show φ w ∈ saddleMinusSide a ∩ {z | z.im < 0 ∧ s*(z.re+2*a)-z.im < 0} from
          ⟨hM,hi,by rw [hL]; linarith⟩) hw
  · have hi : 0 < (φ w).im := by simpa using hIw
    have hL : s*((φ w).re + 2*a) + (φ w).im = -4*w.im := by
      change s*((actualExteriorHolomorphicChart a true w).re + 2*a) + _ = _
      dsimp only [φ,actualExteriorHolomorphicChart,actualExteriorDirection]
      have hE := congrArg (fun r : ℝ => r * w.im) hsq
      norm_num [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, s]
      nlinarith [hE]
    constructor
    · intro hs₀
      exact divided_exterior_eq_sector ha x (j := 2)
        (show φ w ∈ saddleMinusSide a ∩ {z | 0 < z.im ∧ s*(z.re+2*a)+z.im < 0} from
          ⟨hM,hi,by rw [hL]; linarith⟩) hw
    · intro hs₀
      exact divided_exterior_eq_sector ha x (j := 1)
        (show φ w ∈ saddleMinusSide a ∩ {z | 0 < z.im ∧ 0 < s*(z.re+2*a)+z.im} from
          ⟨hM,hi,by rw [hL]; linarith⟩) hw

end WP.Analysis.PainleveKapaevSaddleActual
