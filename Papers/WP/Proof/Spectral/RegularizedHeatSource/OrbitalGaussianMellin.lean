import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The elementary Gaussian change of variables used by (V.16).
All integrations here are over the actual real positive time axis. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set MeasureTheory Real

private theorem gaussian_deformed_halfline (c : ℝ) (hc : 0<c) :
    IntegrableOn (fun x : ℝ => exp (-(x-c/x)^2)) (Ioi (0:ℝ)) ∧
      (∫ x in Ioi (0:ℝ), exp (-(x-c/x)^2)) = √π/2 := by
  let s := Ioi (0:ℝ)
  let g (x : ℝ) := x-c/x
  let f (x : ℝ) := exp (-(g x)^2)
  let d (x : ℝ) := 1+c/x^2
  have hDeriv (x : ℝ) (hx : x∈s) : HasDerivWithinAt g (d x) s x := by
    have h0 : 0<x := hx
    have H := (hasDerivAt_id x).sub ((hasDerivAt_const x c).div (hasDerivAt_id x) h0.ne')
    change HasDerivWithinAt (id - (fun _ : ℝ => c)/id) (d x) s x
    convert H.hasDerivWithinAt using 1
    simp [d,id]
    ring
  have hg : StrictMonoOn g s := by
    intro x hx y hy hxy
    change x-c/x<y-c/y
    linarith [div_le_div_of_nonneg_left hc.le hx hxy.le]
  have hImage : g '' s = univ := by
    refine subset_antisymm (subset_univ _) ?_
    intro y _
    let r := √(y^2+4*c)
    let x := (r+y)/2
    have hrad : 0≤y^2+4*c := by positivity
    have hr : |y| < r := by
      simpa [r,Real.sqrt_sq_eq_abs] using Real.sqrt_lt_sqrt (sq_nonneg y) (show y^2<y^2+4*c by linarith)
    have hxr : 0<x := by dsimp [x]; linarith [(abs_lt.mp hr).1]
    refine ⟨x,hxr,?_⟩
    have hsq : x^2-y*x=c := by
      have h := Real.sq_sqrt hrad
      dsimp [x,r]
      nlinarith
    change x-c/x=y
    field_simp
    nlinarith
  have hGausInt : Integrable (fun x : ℝ => exp (-x^2)) volume := by
    simpa only [neg_mul,one_mul] using integrable_exp_neg_mul_sq (b:=1) one_pos
  have hW0 : IntegrableOn (fun x => |d x| • exp (-(g x)^2)) s := by
    apply (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hDeriv hg.injOn (fun x => exp (-x^2))).mp
    change IntegrableOn (fun x => exp (-x^2)) (Set.image g s)
    rwa [hImage,integrableOn_univ]
  have hd (x : ℝ) : 1≤d x := by
    dsimp [d]
    exact le_add_of_nonneg_right (by positivity)
  have hW : IntegrableOn (fun x => d x*f x) s := by
    simpa only [f,smul_eq_mul,abs_of_nonneg ((show 0≤(1:ℝ) by norm_num).trans (hd _))] using hW0
  have hFI : IntegrableOn f s := by
    apply hW.mono' (by fun_prop)
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_pos (show 0<f x from Real.exp_pos _)]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (hd x)
  let inv (x : ℝ) := c/x
  let v (x : ℝ) := -(c/x^2)
  have hiDeriv (x : ℝ) (hx : x∈s) : HasDerivWithinAt inv (v x) s x := by
    have h0 : 0<x := hx
    have H := (hasDerivAt_const x c).div (hasDerivAt_id x) h0.ne'
    change HasDerivWithinAt ((fun _ : ℝ => c)/id) (v x) s x
    convert H.hasDerivWithinAt using 1
    simp [v,id]
    ring
  have hiInv (x : ℝ) (hx : x∈s) : inv (inv x)=x := by
    have h0 : 0<x := hx
    dsimp [inv]
    field_simp
  have hiS (x : ℝ) (hx : x∈s) : inv x∈s := div_pos hc hx
  have hiInj : InjOn inv s := by
    intro x hx y hy eq
    rw [←hiInv x hx,←hiInv y hy,eq]
  have hiIm : inv '' s=s := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hiS y hy
    · intro hx
      exact ⟨inv x,hiS x hx,hiInv x hx⟩
  have hiF (x : ℝ) (hx : x∈s) : f (inv x)=f x := by
    unfold f
    rw [show g (inv x) = -(g x) by
      change inv x-inv (inv x)=-(x-inv x)
      rw [hiInv _ hx]; ring, neg_sq]
  have hIeq : (∫ x in s, f x) = ∫ x in s, (c/x^2)*f x := by
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hiDeriv hiInj f
    rw [hiIm] at h
    refine h.trans (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_)
    rw [hiF _ hx,smul_eq_mul]
    dsimp [v]
    rw [abs_neg,abs_of_nonneg (by positivity)]
  have hIpart : IntegrableOn (fun x => (c/x^2)*f x) s := by
    refine (hW.sub hFI).congr (ae_of_all _ fun x => ?_)
    dsimp [d,Pi.sub_apply]
    ring
  have hIgauss : (∫ x in s, d x*f x) = √π := by
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hDeriv hg.injOn
      (fun x : ℝ => exp (-x^2))
    rw [hImage,Measure.restrict_univ] at h
    have hg0 : (∫ x : ℝ, exp (-x^2)) = √π := by
      simpa only [neg_mul,one_mul,div_one] using integral_gaussian 1
    rw [hg0] at h
    simpa only [smul_eq_mul,f,abs_of_nonneg ((show 0≤(1:ℝ) by norm_num).trans (hd _))] using h.symm
  have hSum : (∫ x in s, d x*f x) = (∫ x in s, f x)+(∫ x in s, (c/x^2)*f x) := by
    rw [←integral_add hFI hIpart]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp [d]; ring
  refine ⟨hFI,?_⟩
  change (∫ x in s, f x)=_
  rw [←hIeq,hIgauss] at hSum
  linarith

/-- Exact Gaussian integral in the inverse-time coordinate used by the
oriented hyperbolic repetition Mellin transform. -/
theorem orbital_gaussian_inverse_time (c : ℝ) (hc : 0<c) :
    IntegrableOn (fun x : ℝ => exp (-x^2-(c/x)^2)) (Ioi (0:ℝ)) ∧
      (∫ x in Ioi (0:ℝ), exp (-x^2-(c/x)^2)) = exp (-2*c)*√π/2 := by
  obtain ⟨hf,hi⟩ := gaussian_deformed_halfline c hc
  have he (x : ℝ) (hx : 0<x) : exp (-x^2-(c/x)^2) = exp (-2*c)*exp (-(x-c/x)^2) := by
    rw [←Real.exp_add]
    congr 1
    field_simp
    ring
  refine ⟨(hf.const_mul _).congr ((ae_restrict_mem measurableSet_Ioi).mono (fun x hx => (he x hx).symm)),?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,hi]
  ring


/-- Exact Laplace--Gaussian integral for one positive repeated length. -/
theorem orbital_gaussian_mellin (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    IntegrableOn (fun t : ℝ => exp (-a^2*t-b^2/t)/(√t)^3) (Ioi (0:ℝ)) ∧
      (∫ t in Ioi (0:ℝ), exp (-a^2*t-b^2/t)/(√t)^3) = exp (-2*a*b)*√π/b := by
  let s := Ioi (0:ℝ)
  let f (x : ℝ) := exp (-x^2-((a*b)/x)^2)
  let Φ (t : ℝ) := exp (-a^2*t-b^2/t)/(√t)^3
  let C (x : ℝ) := b*x
  obtain ⟨hf,hi⟩ := orbital_gaussian_inverse_time (a*b) (mul_pos ha hb)
  have hScaleImage : C '' s=s := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mul_pos hb hx
    · intro hy
      have hy0 : 0<y := hy
      exact ⟨y/b,div_pos hy0 hb,by dsimp [C]; field_simp⟩
  have hScaleDeriv (x : ℝ) : HasDerivWithinAt C b s x := by
    simpa only [C,id_eq,mul_one] using ((hasDerivAt_id x).const_mul b).hasDerivWithinAt (s:=s)
  have hScaleInj : InjOn C s := fun x _ y _ h => mul_left_cancel₀ hb.ne' h
  have hScaledInt : IntegrableOn (fun x => b*f (C x)) s := by
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi (fun x _ => hScaleDeriv x) hScaleInj f
    change IntegrableOn f (C '' s) ↔ _ at h
    rw [hScaleImage] at h
    simpa only [abs_of_pos hb,smul_eq_mul] using h.mp hf
  have hScaled : (∫ x in s, b*f (C x)) = exp (-2*(a*b))*√π/2 := by
    have h := integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi (fun x _ => hScaleDeriv x) hScaleInj f
    change (∫ x in C '' s, f x)=_ at h
    rw [hScaleImage,hi] at h
    simpa only [abs_of_pos hb,smul_eq_mul] using h.symm
  let g (x : ℝ) := 1/x^2
  let g' (x : ℝ) := -(2/x^3)
  have hG (x : ℝ) (hx : x∈s) : 0<g x := by
    have hx0 : 0<x := hx
    dsimp [g]
    positivity
  have hInv (x : ℝ) (hx : x∈s) : √(g x)=1/x := by
    have hx0 : 0<x := hx
    change √(1/x^2)=1/x
    rw [Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one,Real.sqrt_sq hx0.le]
  have hDeriv (x : ℝ) (hx : x∈s) : HasDerivWithinAt g (g' x) s x := by
    have h0 : 0<x := hx
    have H := (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 h0.ne')
    convert H.hasDerivWithinAt using 1
    unfold g'
    field_simp
    ring
  have hImage : g '' s=s := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hG x hx
    · intro hy
      have hy0 : 0<y := hy
      refine ⟨1/√y,div_pos one_pos (Real.sqrt_pos.mpr hy0),?_⟩
      unfold g
      rw [div_pow,one_pow,one_div_div,Real.sq_sqrt hy0.le,div_one]
  have hInj : InjOn g s := by
    intro x hx y hy hEq
    have h := congrArg Real.sqrt hEq
    rw [hInv _ hx,hInv _ hy,one_div,one_div,inv_inj] at h
    exact h
  have hPull (x : ℝ) (hx : x∈s) : |g' x| • Φ (g x) = (2/b)*(b*f (C x)) := by
    have hx0 : 0<x := hx
    have hAbs : |g' x| = 2/x^3 := by
      dsimp [g']; rw [abs_neg,abs_of_nonneg (by positivity)]
    have hE : -a^2*g x-b^2/g x = -(C x)^2-((a*b)/(C x))^2 := by
      dsimp [g,C]
      field_simp
      ring
    rw [hAbs,smul_eq_mul]
    unfold Φ f
    rw [hE,hInv _ hx]
    field_simp
  have hTransInt : IntegrableOn (fun x => |g' x| • Φ (g x)) s := by
    refine (hScaledInt.const_mul (2/b)).congr ((ae_restrict_mem measurableSet_Ioi).mono (fun x hx => ?_))
    exact (hPull x hx).symm
  have hInt := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hDeriv hInj Φ).mpr hTransInt
  change IntegrableOn Φ (g '' s) at hInt
  rw [hImage] at hInt
  refine ⟨hInt,?_⟩
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hDeriv hInj Φ
  change (∫ x in g '' s, Φ x)=_ at h
  rw [hImage] at h
  change (∫ x in s, Φ x)=_
  rw [h,setIntegral_congr_fun measurableSet_Ioi hPull,integral_const_mul,hScaled]
  rw [show -2*(a*b)=-2*a*b by ring]
  ring

end WP.V5.Stage1.RegularizedHeat
