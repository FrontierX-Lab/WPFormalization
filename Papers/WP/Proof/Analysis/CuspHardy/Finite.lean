import Mathlib

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CuspHardy
open Set MeasureTheory
open scoped _root_.Topology

/-- The ORIGINAL cusp radial mass density, not an arbitrary quadratic form. -/
def massDensity (b:ℝ)(f:ℝ→ℝ)(u:ℝ) : ℝ:=b^2*(f u)^2/(1+b*u)^2

def boundaryFlux (b:ℝ)(f:ℝ→ℝ)(u:ℝ) : ℝ:=b*(f u)^2/(1+b*u)

def fluxDerivative (b:ℝ)(f fp:ℝ→ℝ)(u:ℝ) : ℝ:=
  2*b*f u*fp u/(1+b*u)-massDensity b f u

lemma flux_hasDerivAt (b:ℝ)(f fp:ℝ→ℝ)(u:ℝ)
    (hf:HasDerivAt f (fp u) u)(hden:1+b*u≠0) :
    HasDerivAt (boundaryFlux b f) (fluxDerivative b f fp u) u := by
  have hd:=((hf.pow 2).const_mul b).div
    (((hasDerivAt_id u).const_mul b).const_add 1) hden
  convert hd using 1
  · rfl
  · simp only [fluxDerivative,massDensity,id_eq,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
    field_simp

lemma massDensity_le_flux_energy (b:ℝ)(f fp:ℝ→ℝ)(u:ℝ) :
    massDensity b f u ≤ -2*fluxDerivative b f fp u+4*(fp u)^2 := by
  let x:ℝ:=b*f u/(1+b*u)
  have hm:massDensity b f u=x^2:=by dsimp only [massDensity,x];rw [div_pow,mul_pow]
  have hd:fluxDerivative b f fp u=2*x*fp u-x^2:=by
    rw [fluxDerivative,hm]
    dsimp only [x]
    ring
  rw [hm,hd]
  nlinarith [sq_nonneg (x-2*fp u)]

/-- Finite-interval Hardy bound with the actual cusp metric and an explicit
boundary term. The stronger constant4 is proved, then the paper's8 follows. -/
theorem finite_cusp_hardy_sharp (b R:ℝ)(hb:0 < b)(hR:0 ≤ R)
    (f fp:ℝ→ℝ)(hf:∀u∈Icc (0:ℝ) R,HasDerivAt f (fp u) u)
    (hfp:ContinuousOn fp (Icc (0:ℝ) R)) :
    (∫u in (0:ℝ)..R,massDensity b f u) ≤ 2*b*(f 0)^2+4*(∫u in (0:ℝ)..R,(fp u)^2) := by
  have hfc:ContinuousOn f (Icc (0:ℝ) R):=
    fun u hu=>(hf u hu).continuousAt.continuousWithinAt
  have hden:∀u∈Icc (0:ℝ) R,0 < 1+b*u:=by
    intro u hu
    have hp:0 ≤ b*u:=mul_nonneg hb.le hu.1
    linarith
  have hdc:ContinuousOn (fun u:ℝ=>1+b*u) (Icc (0:ℝ) R):=by fun_prop
  have hmass:ContinuousOn (massDensity b f) (Icc (0:ℝ) R):=
    (continuousOn_const.mul (hfc.pow 2)).div (hdc.pow 2)
      (fun u hu=>pow_ne_zero _ (hden u hu).ne')
  have hflux:ContinuousOn (fluxDerivative b f fp) (Icc (0:ℝ) R):=by
    exact ((continuousOn_const.mul hfc |>.mul hfp).div hdc
      (fun u hu=>(hden u hu).ne')).sub hmass
  have hiMass:IntervalIntegrable (massDensity b f) volume 0 R:=
    hmass.intervalIntegrable_of_Icc hR
  have hiFlux:IntervalIntegrable (fluxDerivative b f fp) volume 0 R:=
    hflux.intervalIntegrable_of_Icc hR
  have hiEnergy:IntervalIntegrable (fun u=>(fp u)^2) volume 0 R:=
    (hfp.pow 2).intervalIntegrable_of_Icc hR
  have hFTC:(∫u in (0:ℝ)..R,fluxDerivative b f fp u)=boundaryFlux b f R-boundaryFlux b f 0:=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hiFlux
    intro u hu
    have hu':u∈Icc (0:ℝ) R:=by simpa only [uIcc_of_le hR] using hu
    exact flux_hasDerivAt b f fp u (hf u hu') (hden u hu').ne'
  have hbnd:0 ≤ boundaryFlux b f R:=by
    exact div_nonneg (mul_nonneg hb.le (sq_nonneg _)) (hden R ⟨hR,le_rfl⟩).le
  have hzero:boundaryFlux b f 0=b*(f 0)^2:=by simp only [boundaryFlux,mul_zero,add_zero,div_one]
  have hbound: (∫u in (0:ℝ)..R,massDensity b f u) ≤
      ∫u in (0:ℝ)..R,(-2*fluxDerivative b f fp u+4*(fp u)^2):=by
    apply intervalIntegral.integral_mono_on hR hiMass
      ((hiFlux.const_mul (-2)).add (hiEnergy.const_mul 4))
    intro u hu
    exact massDensity_le_flux_energy b f fp u
  rw [intervalIntegral.integral_add (hiFlux.const_mul (-2)) (hiEnergy.const_mul 4),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hFTC,hzero] at hbound
  linarith

/-- The original finite-radius cusp estimate on the absolutely continuous
representative of a weak radial function. The boundary at R is free. -/
theorem finite_cusp_hardy_sharp_of_absolutelyContinuous (b R : ℝ) (hb : 0 < b)
    (hR : 0 ≤ R) (f : ℝ → ℝ) (hf : AbsolutelyContinuousOnInterval f 0 R)
    (hEnergy : IntervalIntegrable (fun u => (deriv f u)^2) volume 0 R) :
    IntervalIntegrable (massDensity b f) volume 0 R ∧
      (∫ u in (0 : ℝ)..R, massDensity b f u) ≤
        2*b*(f 0)^2+4*(∫ u in (0 : ℝ)..R, (deriv f u)^2) := by
  have hden (u : ℝ) (hu : u ∈ uIcc 0 R) : 0 < 1+b*u := by
    rw [uIcc_of_le hR] at hu
    linarith [mul_nonneg hb.le hu.1]
  have hd : ContinuousOn (fun u : ℝ => 1+b*u) (uIcc 0 R) := by fun_prop
  have hm : ContinuousOn (massDensity b f) (uIcc 0 R) :=
    (continuousOn_const.mul (hf.continuousOn.pow 2)).div (hd.pow 2)
      (fun u hu => pow_ne_zero _ (hden u hu).ne')
  have hi : IntervalIntegrable (massDensity b f) volume 0 R := hm.intervalIntegrable
  have hdc : ContDiffOn ℝ 1 (fun u : ℝ => 1+b*u) (uIcc 0 R) := by fun_prop
  have hw : ContDiffOn ℝ 1 (fun u : ℝ => b/(1+b*u)) (uIcc 0 R) :=
    contDiffOn_const.div hdc (fun u hu => (hden u hu).ne')
  have hflux : AbsolutelyContinuousOnInterval (boundaryFlux b f) 0 R := by
    convert (hf.fun_mul hf).fun_mul hw.absolutelyContinuousOnInterval using 1
    funext u
    unfold boundaryFlux
    ring
  have hderiv (u : ℝ) (hu : u ∈ uIcc 0 R) (hfu : DifferentiableAt ℝ f u) :
      deriv (boundaryFlux b f) u = fluxDerivative b f (deriv f) u :=
    (flux_hasDerivAt b f (deriv f) u hfu.hasDerivAt (hden u hu).ne').deriv
  have hpoint : massDensity b f ≤ᵐ[volume.restrict (Icc 0 R)]
      (fun u => (-2)*deriv (boundaryFlux b f) u+4*(deriv f u)^2) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hf.ae_differentiableAt]
      with u hu hdiff
    have hu' : u ∈ uIcc 0 R := by rwa [uIcc_of_le hR]
    change massDensity b f u ≤ _
    rw [hderiv u hu' (hdiff hu')]
    exact massDensity_le_flux_energy b f (deriv f) u
  have hfluxInt := hflux.intervalIntegrable_deriv.const_mul (-2)
  have hbound := intervalIntegral.integral_mono_ae_restrict hR hi
    (hfluxInt.add (hEnergy.const_mul 4)) hpoint
  have hFTC := hflux.integral_deriv_eq_sub
  rw [intervalIntegral.integral_add hfluxInt (hEnergy.const_mul 4),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hFTC] at hbound
  have hbnd : 0 ≤ boundaryFlux b f R :=
    div_nonneg (mul_nonneg hb.le (sq_nonneg _)) (hden R (by simp [hR])).le
  have hzero : boundaryFlux b f 0 = b*(f 0)^2 := by simp [boundaryFlux]
  rw [hzero] at hbound
  exact ⟨hi, by linarith⟩

theorem finite_cusp_hardy (b R:ℝ)(hb:0 < b)(hR:0 ≤ R)
    (f fp:ℝ→ℝ)(hf:∀u∈Icc (0:ℝ) R,HasDerivAt f (fp u) u)
    (hfp:ContinuousOn fp (Icc (0:ℝ) R)) :
    (∫u in (0:ℝ)..R,b^2*|f u|^2/(1+b*u)^2) ≤
      2*b*|f 0|^2+8*(∫u in (0:ℝ)..R,|fp u|^2) := by
  have he:0 ≤ ∫u in (0:ℝ)..R,(fp u)^2:=
    intervalIntegral.integral_nonneg hR (fun _ _=>sq_nonneg _)
  have h:=finite_cusp_hardy_sharp b R hb hR f fp hf hfp
  change (∫u in (0:ℝ)..R,b^2*(f u)^2/(1+b*u)^2) ≤ _ at h
  simpa only [sq_abs] using (show (∫u in (0:ℝ)..R,b^2*(f u)^2/(1+b*u)^2) ≤
    2*b*(f 0)^2+8*(∫u in (0:ℝ)..R,(fp u)^2) by linarith)

end WP.V5.Spectral.CuspHardy
