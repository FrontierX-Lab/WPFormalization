import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderOppositeSideDisplacement
import Mathlib.Analysis.Calculus.DSlope

/-! A same-side physical Green row retains its uniform end decay in the
fixed area coordinate, with the actual parabolic distance at zero waist. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Stage1.FermiCollar

/-- The finite angular displacement slope in the fixed physical chart. -/
def cylinderAngularSlope (ell ξ : ℝ) : ℝ :=
  (ξ / 2) * dslope Real.sinh 0 (ell * ξ / 2)

/-- This angular slope includes its zero-waist limit. -/
theorem continuous_cylinderAngularSlope :
    Continuous (fun q : ℝ × ℝ => cylinderAngularSlope q.1 q.2) := by
  have h : Continuous (dslope Real.sinh 0) := by
    apply continuous_iff_continuousAt.mpr
    intro d
    rcases eq_or_ne d 0 with rfl | hd
    · exact continuousAt_dslope_same.mpr (Real.differentiable_sinh 0)
    · exact (continuousAt_dslope_of_ne hd).mpr (Real.continuous_sinh.continuousAt)
  exact (continuous_snd.div_const 2).mul (h.comp ((continuous_fst.mul continuous_snd).div_const 2))

private theorem cylinderAngularSlope_zero (ξ : ℝ) : cylinderAngularSlope 0 ξ = ξ / 2 := by
  simp [cylinderAngularSlope,dslope_same,Real.deriv_sinh]

private theorem cylinderAngularSlope_real (ell ξ : ℝ) (hell : ell ≠ 0) :
    cylinderAngularSlope ell ξ = Real.sinh (ell * ξ / 2) / ell := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [cylinderAngularSlope]
  have hArg : ell * ξ / 2 ≠ 0 := div_ne_zero (mul_ne_zero hell hξ) (by norm_num)
  rw [cylinderAngularSlope,dslope_of_ne _ hArg,slope_def_field,Real.sinh_zero,sub_zero,sub_zero]
  field_simp [hell,hξ]

theorem cylinderAngularSlope_square_lower (ell ξ : ℝ) (hell : 0 ≤ ell) :
    (ξ / 2) ^ 2 ≤ cylinderAngularSlope ell ξ ^ 2 := by
  rcases eq_or_lt_of_le hell with rfl | hell
  · rw [cylinderAngularSlope_zero]
  rw [cylinderAngularSlope_real ell ξ hell.ne']
  have hAbs (x : ℝ) : |x| ≤ |Real.sinh x| := by
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx,abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx)]
      exact Real.self_le_sinh_iff.mpr hx
    · rw [← abs_neg x,← abs_neg (Real.sinh x),← Real.sinh_neg]
      have hx' := neg_nonneg.mpr (le_of_not_ge hx)
      rw [abs_of_nonneg hx',abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx')]
      exact Real.self_le_sinh_iff.mpr hx'
  have h := div_le_div_of_nonneg_right (hAbs (ell * ξ / 2)) hell.le
  have hL : |ξ / 2| ≤ |Real.sinh (ell * ξ / 2) / ell| := by
    calc
      _ = |ell * ξ / 2| / ell := by
        rw [show ell * ξ / 2 = ell * (ξ/2) by ring,abs_mul,abs_of_pos hell]
        field_simp [hell.ne']
      _ ≤ |Real.sinh (ell * ξ / 2)| / ell := h
      _ = _ := by rw [abs_div,abs_of_pos hell]
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hL

private def cylinderRadialLength (ell a : ℝ) : ℝ := Real.sqrt (ell ^ 2 + a ^ 2)

private theorem cylinderRadialLength_pos (ell a : ℝ) (ha : 0 < a) :
    0 < cylinderRadialLength ell a := Real.sqrt_pos.2 (by positivity)

private theorem cylinderRadialLength_ge (ell a : ℝ) (ha : 0 ≤ a) :
    a ≤ cylinderRadialLength ell a := by
  unfold cylinderRadialLength
  exact (Real.le_sqrt ha (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg ell))

private theorem cylinderRadialLength_le (ell a : ℝ) (hell : 0 ≤ ell) (ha : 0 ≤ a) :
    cylinderRadialLength ell a ≤ ell + a := by
  unfold cylinderRadialLength
  exact (Real.sqrt_le_left (add_nonneg hell ha)).mpr (by nlinarith [mul_nonneg hell ha])

/-- Twice the cosine minus two of the actual distance, in a stable
formula on the same side of the waist. `ξ` includes the full integer
deck shift in the original period-one coordinate. -/
def sameSideCylinderDisplacement (ell a b ξ : ℝ) : ℝ :=
  let P := cylinderRadialLength ell a * cylinderRadialLength ell b
  2 * (a - b) ^ 2 / (P + a * b + ell ^ 2) + 4 * P * cylinderAngularSlope ell ξ ^ 2

/-- The actual same-side displacement varies on fixed area coordinates
all the way to zero waist when the two points have positive heights. -/
theorem continuousOn_sameSideCylinderDisplacement :
    ContinuousOn (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
      sameSideCylinderDisplacement q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | 0 < q.2.1 ∧ 0 < q.2.2.1} := by
  let a (q : ℝ × (ℝ × (ℝ × ℝ))) := q.2.1
  let b (q : ℝ × (ℝ × (ℝ × ℝ))) := q.2.2.1
  let ξ (q : ℝ × (ℝ × (ℝ × ℝ))) := q.2.2.2
  let P (q : ℝ × (ℝ × (ℝ × ℝ))) := cylinderRadialLength q.1 (a q) * cylinderRadialLength q.1 (b q)
  have hA : Continuous a := continuous_fst.comp continuous_snd
  have hB : Continuous b := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hX : Continuous ξ := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hP : Continuous P := by unfold P cylinderRadialLength; fun_prop
  change ContinuousOn (fun q => 2 * (a q-b q)^2 / (P q+a q*b q+q.1^2) +
    4 * P q * cylinderAngularSlope q.1 (ξ q)^2) _
  apply ContinuousOn.add
  · apply (continuous_const.mul ((hA.sub hB).pow 2)).continuousOn.div
      ((hP.add (hA.mul hB)).add (continuous_fst.pow 2)).continuousOn
    intro q hq
    change 0 < a q ∧ 0 < b q at hq
    have hP₀ : 0 ≤ P q := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hP₀ (mul_pos hq.1 hq.2))
      (sq_nonneg _)).ne'
  · exact ((continuous_const.mul hP).mul
      ((continuous_cylinderAngularSlope.comp (continuous_fst.prodMk hX)).pow 2)).continuousOn

/-- The stable same-side formula is the exact original Fermi displacement
at positive waist. -/
theorem sameSideCylinderDisplacement_positive (ell a b x y : ℝ) (hell : 0 < ell)
    (ha : 0 < a) (hb : 0 < b) :
    2 * (Real.cosh (dist (fermiPoint (Real.arsinh (a/ell)) (ell*x))
      (fermiPoint (Real.arsinh (b/ell)) (ell*y))) - 1) =
      sameSideCylinderDisplacement ell a b (x-y) := by
  let A := cylinderRadialLength ell a
  let B := cylinderRadialLength ell b
  let d := ell * (x - y)
  have hA : 0 < A := cylinderRadialLength_pos ell a ha
  have hB : 0 < B := cylinderRadialLength_pos ell b hb
  have hC (v : ℝ) : Real.cosh (Real.arsinh (v / ell)) = cylinderRadialLength ell v / ell := by
    have he : 1 + v ^ 2 / ell ^ 2 = (ell ^ 2 + v ^ 2) / ell ^ 2 := by
      field_simp [hell.ne']
    rw [Real.cosh_arsinh,div_pow,he,cylinderRadialLength,Real.sqrt_div (by positivity),
      Real.sqrt_sq hell.le]
  have hCosh : Real.cosh d = 1 + 2 * Real.sinh (d / 2) ^ 2 := by
    have h := Real.cosh_two_mul (d / 2)
    rw [show 2 * (d / 2) = d by ring] at h
    nlinarith [Real.cosh_sq_sub_sinh_sq (d / 2)]
  have hRad : 2 * (A * B - a * b - ell ^ 2) / ell ^ 2 =
      2 * (a-b)^2 / (A * B + a*b + ell^2) := by
    have hD : 0 < A * B + a*b + ell^2 := by positivity
    have hAsq : A^2 = ell^2+a^2 := Real.sq_sqrt (by positivity)
    have hBsq : B^2 = ell^2+b^2 := Real.sq_sqrt (by positivity)
    apply (div_eq_div_iff (sq_pos_of_pos hell).ne' hD.ne').mpr
    calc
      _ = 2 * ((A*B)^2 - (a*b+ell^2)^2) := by ring
      _ = _ := by rw [mul_pow,hAsq,hBsq]; ring
  simp only [fermi_cosh_distance_of_coordinates,Real.sinh_arsinh,hC]
  rw [show ell*x-ell*y = d by dsimp only [d]; ring,hCosh]
  change 2 * (A / ell * (B / ell) * (1+2*Real.sinh (d/2)^2) - a / ell * (b / ell) - 1) = _
  rw [sameSideCylinderDisplacement,cylinderAngularSlope_real ell _ hell.ne']
  rw [← hRad]
  have hd : ell*(x-y)/2 = d/2 := rfl
  rw [hd]
  field_simp [hell.ne']
  ring

/-- The stable same-side displacement simplifies to the actual positive
width cusp expression at zero waist. -/
theorem sameSideCylinderDisplacement_zero_formula (a b ξ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    sameSideCylinderDisplacement 0 a b ξ = (a-b)^2/(a*b) + a*b*ξ^2 := by
  rw [sameSideCylinderDisplacement,cylinderAngularSlope_zero]
  have hA : cylinderRadialLength 0 a = a := by simp [cylinderRadialLength,Real.sqrt_sq ha.le]
  have hB : cylinderRadialLength 0 b = b := by simp [cylinderRadialLength,Real.sqrt_sq hb.le]
  rw [hA,hB]
  field_simp [ha.ne',hb.ne',show a*b+a*b+(0:ℝ)^2 ≠ 0 by positivity]
  ring

/-- The same stable formula at zero waist is the exact physical
parabolic distance between the original same-side cusp points. -/
theorem sameSideCylinderDisplacement_zero (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let p : ℍ := ⟨⟨x,a⁻¹⟩,inv_pos.mpr ha⟩
    let q : ℍ := ⟨⟨y,b⁻¹⟩,inv_pos.mpr hb⟩
    2 * (Real.cosh (dist p q) - 1) = sameSideCylinderDisplacement 0 a b (x-y) := by
  dsimp only
  rw [UpperHalfPlane.cosh_dist',sameSideCylinderDisplacement_zero_formula a b (x-y) ha hb]
  change 2 * (((x-y)^2 + a⁻¹ ^ 2 + b⁻¹ ^ 2) / (2 * a⁻¹ * b⁻¹) - 1) = _
  field_simp [ha.ne',hb.ne']
  ring

/-- On a fixed transition band and a separated outward ray the same-side
physical displacement has the uniform radial and longitudinal growth
needed for square-integrable original cutoff rows. -/
theorem sameSideCylinderDisplacement_separated_lower (A₀ A₁ B : ℝ)
    (hA₀ : 0 < A₀) (hA₁ : A₀ ≤ A₁) (hB : 2 * A₁ ≤ B) :
    ∃ c > (0 : ℝ), ∀ ell a b ξ : ℝ, 0 ≤ ell → ell ≤ 1 → A₀ ≤ a → a ≤ A₁ → B ≤ b →
      c * b * (1 + ξ ^ 2) ≤ sameSideCylinderDisplacement ell a b ξ := by
  have hA₁₀ : 0 < A₁ := hA₀.trans_le hA₁
  have hB₀ : 0 < B := by linarith
  let D := (1+A₁)*(1+B⁻¹)+A₁+B⁻¹
  have hD : 0 < D := by dsimp only [D]; positivity
  let c := min ((2*D)⁻¹) A₀
  refine ⟨c,lt_min (by positivity) hA₀,?_⟩
  intro ell a b ξ hEll hEll₁ ha ha' hb
  have ha₀ := hA₀.trans_le ha
  have hb₀ := hB₀.trans_le hb
  let p := cylinderRadialLength ell a * cylinderRadialLength ell b
  have hp : 0 < p := mul_pos (cylinderRadialLength_pos ell a ha₀)
    (cylinderRadialLength_pos ell b hb₀)
  have hInv : 1 ≤ B⁻¹ * b := by
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hB₀).mpr (by simpa only [one_mul] using hb)
  have hPL : a*b ≤ p := mul_le_mul (cylinderRadialLength_ge ell a ha₀.le)
    (cylinderRadialLength_ge ell b hb₀.le) hb₀.le (Real.sqrt_nonneg _)
  have hPU : p ≤ (1+A₁) * ((1+B⁻¹)*b) := by
    apply mul_le_mul
    · exact (cylinderRadialLength_le ell a hEll ha₀.le).trans (by linarith)
    · calc
        _ ≤ ell+b := cylinderRadialLength_le ell b hEll hb₀.le
        _ ≤ (1+B⁻¹)*b := by linarith only [hEll₁,hInv]
    · exact Real.sqrt_nonneg _
    · linarith
  have hDen : p+a*b+ell^2 ≤ D*b := by
    have hEllTwo : ell^2 ≤ 1 := by nlinarith [mul_nonneg hEll (sub_nonneg.mpr hEll₁)]
    have hAB := mul_le_mul_of_nonneg_right ha' hb₀.le
    dsimp only [D]
    nlinarith only [hPU,hEllTwo,hAB,hInv]
  have hPos : 0 < p+a*b+ell^2 := by positivity
  have hGap : b/2 ≤ b-a := by linarith
  have hNum : b^2 / 2 ≤ 2*(a-b)^2 := by
    have hHalf : 0 ≤ b/2 := by positivity
    have h := (sq_le_sq₀ hHalf (hHalf.trans hGap)).mpr hGap
    nlinarith only [h]
  have hRad : (2*D)⁻¹ * b ≤ 2*(a-b)^2 / (p+a*b+ell^2) := by
    calc
      _ = (b^2/2)/(D*b) := by field_simp [hD.ne',hb₀.ne']
      _ ≤ (b^2/2)/(p+a*b+ell^2) := div_le_div_of_nonneg_left (by positivity) hPos hDen
      _ ≤ _ := div_le_div_of_nonneg_right hNum hPos.le
  have hAng : A₀ * b * ξ^2 ≤ 4*p*cylinderAngularSlope ell ξ ^ 2 := by
    have h1 := cylinderAngularSlope_square_lower ell ξ hEll
    have h2 := (mul_le_mul_of_nonneg_right ha hb₀.le).trans hPL
    calc
      _ = (4*(A₀*b))*(ξ/2)^2 := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h1 (sq_nonneg _)
        (by positivity)
  have hc₁ : c ≤ (2*D)⁻¹ := min_le_left _ _
  have hc₂ : c ≤ A₀ := min_le_right _ _
  change _ ≤ 2*(a-b)^2/(p+a*b+ell^2) + 4*p*cylinderAngularSlope ell ξ^2
  rw [mul_add,mul_one]
  exact add_le_add ((mul_le_mul_of_nonneg_right hc₁ hb₀.le).trans hRad)
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₂ hb₀.le) (sq_nonneg _)).trans hAng)

/-- Toward the physical waist, a positive cylinder has one inward
bound with the same area-coordinate power as its parabolic limit. -/
theorem sameSideCylinderDisplacement_inward_lower (A ell a b ξ : ℝ)
    (hA : 0 < A) (hEll : 0 ≤ ell) (hEllA : ell ≤ A) (ha : A ≤ a) (hb : 0 < b)
    (hbA : b ≤ A/2) :
    let q := Real.sqrt (ell^2+b^2)
    (A/8)*q*(q⁻¹^2+ξ^2) ≤ sameSideCylinderDisplacement ell a b ξ := by
  dsimp only
  let q := cylinderRadialLength ell b
  let p := cylinderRadialLength ell a * q
  let D := p+a*b+ell^2
  have ha₀ : 0 < a := hA.trans_le ha
  have hq : 0 < q := cylinderRadialLength_pos ell b hb
  have hp : 0 < p := mul_pos (cylinderRadialLength_pos ell a ha₀) hq
  have hbq : b ≤ q := cylinderRadialLength_ge ell b hb.le
  have hℓq : ell ≤ q := (Real.le_sqrt hEll (by positivity)).mpr
    (le_add_of_nonneg_right (sq_nonneg b))
  have hPmin : a*q ≤ p := mul_le_mul_of_nonneg_right (cylinderRadialLength_ge ell a ha₀.le) hq.le
  have hPmax : p ≤ 2*a*q := by
    apply mul_le_mul_of_nonneg_right _ hq.le
    exact (cylinderRadialLength_le ell a hEll ha₀.le).trans (by linarith [hEllA.trans ha])
  have hDen : D ≤ 4*a*q := by
    have hAB := mul_le_mul_of_nonneg_left hbq ha₀.le
    have hE : ell^2 ≤ a*q := by
      rw [pow_two]
      exact mul_le_mul (hEllA.trans ha) hℓq hEll ha₀.le
    dsimp only [D]
    nlinarith only [hPmax,hAB,hE]
  have hD : 0 < D := by dsimp only [D]; positivity
  have hGap : a/2 ≤ a-b := by linarith
  have hNum : a^2/2 ≤ 2*(a-b)^2 := by
    have h := (sq_le_sq₀ (by positivity : 0 ≤ a/2) ((by positivity : 0 ≤ a/2).trans hGap)).mpr hGap
    linarith only [h,show (a/2)^2 = a^2/4 by ring]
  have hR : A/(8*q) ≤ 2*(a-b)^2/D := by
    calc
      _ ≤ a/(8*q) := div_le_div_of_nonneg_right ha (by positivity)
      _ = (a^2/2)/(4*a*q) := by field_simp [ha₀.ne',hq.ne']; ring
      _ ≤ (a^2/2)/D := div_le_div_of_nonneg_left (by positivity) hD hDen
      _ ≤ _ := div_le_div_of_nonneg_right hNum hD.le
  have hAng : a*q*ξ^2 ≤ 4*p*cylinderAngularSlope ell ξ^2 := by
    have h := cylinderAngularSlope_square_lower ell ξ hEll
    calc
      _ ≤ p*ξ^2 := mul_le_mul_of_nonneg_right hPmin (sq_nonneg ξ)
      _ = 4*p*(ξ/2)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hR' : (A/8)*q*q⁻¹^2 = A/(8*q) := by field_simp [hq.ne']
  change (A/8)*q*(q⁻¹^2+ξ^2) ≤ 2*(a-b)^2/D+4*p*cylinderAngularSlope ell ξ^2
  rw [mul_add,hR']
  refine add_le_add hR ?_
  exact (mul_le_mul_of_nonneg_right (by
    apply mul_le_mul_of_nonneg_right _ hq.le
    linarith only [ha,hA]) (sq_nonneg ξ)).trans hAng

end WP.V5.Spectral.SchulzeExact
