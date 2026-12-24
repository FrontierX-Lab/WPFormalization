import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingSignedCyclicChart

/-! The sign of the stable physical radial coordinate is fixed by the
original lifted waist semicircle, uniformly for every positive waist. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane Matrix MatrixGroups

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Stage1.FermiCollar

private theorem literal_positive_pinching_fermi_matrix (s : ℝ) (hs : 0 < s) :
    let w := 2 * Real.cosh (s/4)
    let c := 2 * Real.sinh (s/2)
    let ρ := Real.exp (s/4)
    let x := Real.sqrt 2 * Real.sqrt (w/2) / Real.sqrt c
    (literalPositivePinchingFermiFrame s hs).val = !![x,-x;ρ*x,-ρ⁻¹*x] := by
  dsimp only
  let w := 2 * Real.cosh (s/4)
  let c := 2 * Real.sinh (s/2)
  let ρ := Real.exp (s/4)
  let t := Real.exp (s/2)
  let q := Real.sqrt 2
  let u := Real.sqrt (w/2)
  let k := Real.sqrt c
  let e := (t-(w-1))/(w/2)
  have hW₀ : 0 < w := by dsimp only [w]; positivity
  have hC₀ : 0 < c := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by positivity))
  have hq := (Real.sqrt_pos.mpr (by norm_num : 0 < (2:ℝ))).ne'
  have hu : u ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hk : k ≠ 0 := (Real.sqrt_pos.mpr hC₀).ne'
  have hρ : ρ ≠ 0 := Real.exp_ne_zero _
  have hq2 : q^2 = 2 := Real.sq_sqrt (by norm_num)
  have hu2 : u^2 = w/2 := Real.sq_sqrt (by positivity)
  have hk2 : k^2 = c := Real.sq_sqrt hC₀.le
  have hW : w = ρ+ρ⁻¹ := by dsimp only [w,ρ]; rw [Real.cosh_eq,Real.exp_neg]; ring
  have hT : t = ρ^2 := by dsimp only [t,ρ]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hC : c = (ρ-ρ⁻¹)*w := by
    have hExp : Real.exp (-(s/2)) = (ρ⁻¹)^2 := by
      rw [Real.exp_neg,show Real.exp (s/2)=t from rfl,hT,inv_pow]
    dsimp only [c]
    rw [Real.sinh_eq,hExp,show Real.exp (s/2)=t from rfl,hT,hW]; ring
  have hT' : t+1 = ρ*w := by rw [hT,hW,mul_add,mul_inv_cancel₀ hρ]; ring
  have hE : e = 2*(ρ-1) := by
    dsimp only [e]
    field_simp [hW₀.ne']
    linear_combination hT'
  have hF : q*u+q⁻¹*(e*u) = ρ*(q*u) := by
    rw [hE]
    have hQi : q⁻¹*2 = q := by rw [← hq2,pow_two,← mul_assoc,inv_mul_cancel₀ hq,one_mul]
    calc
      _ = q*u+(q⁻¹*2)*(ρ-1)*u := by ring
      _ = _ := by rw [hQi]; ring
  have hScale : (q*u)^2 = w := by rw [mul_pow,hq2,hu2]; ring
  have hG : q⁻¹*u⁻¹ * k^2 = (ρ-ρ⁻¹)*(q*u) := by
    rw [hk2,hC,← hScale,pow_two]
    field_simp [hq,hu]
  unfold literalPositivePinchingFermiFrame literalPinchingWorldFrame
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  change !![q,0;q,q⁻¹] * !![u,0;e*u,u⁻¹] * !![k⁻¹,-k⁻¹;0,k] =
    !![q*u/k,-(q*u/k);ρ*(q*u/k),-ρ⁻¹*(q*u/k)]
  rw [Matrix.mul_fin_two,Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j
  · simp; rw [div_eq_mul_inv]
  · simp <;> rw [div_eq_mul_inv] <;> ring
  · simp; rw [hF,div_eq_mul_inv]; ring
  · simp; rw [hF,div_eq_mul_inv]
    have hG' : q⁻¹*u⁻¹*k = (ρ-ρ⁻¹)*(q*u)*k⁻¹ := calc
      _ = (q⁻¹*u⁻¹*k^2)*k⁻¹ := by field_simp [hk] <;> ring
      _ = _ := by rw [hG]
    rw [hG']
    ring

private theorem literal_positive_pinching_fermi_action (s : ℝ) (hs : 0 < s) (z : ℍ) :
    let ρ := Real.exp (s/4)
    ((literalPositivePinchingFermiFrame s hs • z : ℍ) : ℂ) =
      ((z : ℂ)-1)/((ρ : ℂ)*(z : ℂ)-((ρ⁻¹ : ℝ) : ℂ)) := by
  dsimp only
  let ρ := Real.exp (s/4)
  let w := 2 * Real.cosh (s/4)
  let c := 2 * Real.sinh (s/2)
  let x := Real.sqrt 2 * Real.sqrt (w/2) / Real.sqrt c
  have hc : 0 < c := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by positivity))
  have hx : x ≠ 0 := (by dsimp only [x]; positivity : 0 < x).ne'
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  change ((((literalPositivePinchingFermiFrame s hs).val 0 0 : ℝ) : ℂ) * (z : ℂ) +
      (((literalPositivePinchingFermiFrame s hs).val 0 1 : ℝ) : ℂ)) /
      ((((literalPositivePinchingFermiFrame s hs).val 1 0 : ℝ) : ℂ) * (z : ℂ) +
      (((literalPositivePinchingFermiFrame s hs).val 1 1 : ℝ) : ℂ)) = _
  rw [literal_positive_pinching_fermi_matrix s hs]
  change ((x : ℂ)*(z : ℂ)+((-x : ℝ):ℂ))/(((ρ*x:ℝ):ℂ)*(z:ℂ)+((-ρ⁻¹*x:ℝ):ℂ)) = _
  simp only [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_inv]
  rw [show (x : ℂ)*(z : ℂ) + -(x : ℂ)=(x : ℂ)*((z : ℂ)-1) by ring,
    show (ρ : ℂ)*(x : ℂ)*(z : ℂ) + -(ρ : ℂ)⁻¹*(x : ℂ) =
      (x : ℂ)*((ρ : ℂ)*(z : ℂ)-(ρ : ℂ)⁻¹) by ring,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hx)]

/-- Positive signed area of the literal frame points is precisely the
retained side of the original marked semicircle; negative signed area
is in the open disk, for every positive waist. -/
theorem literal_positive_pinching_point_outside_axis_iff (s : ℝ) (hs : 0 < s) (a t : ℝ) :
    let w := 2*Real.cosh (s/4)
    let z := literalPositivePinchingPoint s hs a t
    w^2/4-1 < (z.re-w/2)^2+z.im^2 ↔ 0 < a := by
  dsimp only
  let w := 2 * Real.cosh (s/4)
  let ρ := Real.exp (s/4)
  let z := fermiPoint (Real.arsinh (a/s)) (s*t)
  let u := literalPositivePinchingPoint s hs a t
  let B := (ρ : ℂ)*(z : ℂ)-((ρ⁻¹ : ℝ) : ℂ)
  let D := Complex.normSq B
  have hρ : 0 < ρ := Real.exp_pos _
  have hρinv : ρ*ρ⁻¹ = 1 := mul_inv_cancel₀ hρ.ne'
  have hW : w = ρ+ρ⁻¹ := by dsimp only [w,ρ]; rw [Real.cosh_eq,Real.exp_neg]; ring
  have hW₀ : 2 < w := by
    have h := Real.one_lt_cosh.mpr (by positivity : s/4 ≠ 0)
    dsimp only [w]
    linarith
  have hB : B ≠ 0 := by
    intro h
    have hIm := congrArg Complex.im h
    simp only [B,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      add_zero,sub_zero,Complex.zero_im,UpperHalfPlane.coe_im] at hIm
    exact (mul_pos hρ z.im_pos).ne' hIm
  have hD : 0 < D := Complex.normSq_pos.mpr hB
  have hAction : (u : ℂ) = ((z : ℂ)-1)/B := literal_positive_pinching_fermi_action s hs z
  have hNorm : Complex.normSq (u : ℂ) - w*u.re + 1 = (w^2-4)*z.re/D := by
    change Complex.normSq (u : ℂ) - w*(u : ℂ).re + 1 = _
    rw [hAction,Complex.normSq_div,Complex.div_re]
    let N := (((z : ℂ)-1).re*B.re+((z : ℂ)-1).im*B.im)
    rw [← add_div]
    change Complex.normSq ((z : ℂ)-1)/D - w*(N/D) + 1 = _
    have hDiv : Complex.normSq ((z : ℂ)-1)/D - w*(N/D) + 1 =
        (Complex.normSq ((z : ℂ)-1)-w*N+D)/D := by field_simp [hD.ne'] <;> ring
    rw [hDiv]
    congr 1
    simp only [N,D,B,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
      Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,zero_mul,
      sub_zero,add_zero,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
    rw [hW]
    linear_combination -(z.re^2+z.im^2+2*z.re+1)*hρinv
  have hDist : (u.re-w/2)^2+u.im^2-(w^2/4-1) = (w^2-4)*z.re/D := by
    rw [← hNorm,Complex.normSq_apply]
    change _ = u.re*u.re+u.im*u.im-w*u.re+1
    ring
  have hSep : 0 < w^2-4 := by nlinarith only [hW₀,sq_nonneg (w-2)]
  have hz : 0 < z.re ↔ 0 < a := by
    change 0 < Real.exp (s*t)*Real.sinh (Real.arsinh (a/s))/Real.cosh (Real.arsinh (a/s)) ↔ _
    rw [Real.sinh_arsinh,div_pos_iff_of_pos_right (Real.cosh_pos _),
      mul_pos_iff_of_pos_left (Real.exp_pos _),div_pos_iff_of_pos_right hs]
  rw [← sub_pos,hDist,div_pos_iff_of_pos_right hD,mul_pos_iff_of_pos_left hSep,hz]

end WP.V5.Spectral.SchulzeExact
