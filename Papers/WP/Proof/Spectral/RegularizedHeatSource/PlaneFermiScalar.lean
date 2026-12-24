import Papers.WP.Proof.Spectral.RegularizedHeatSource.PlaneMellinContinuation
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-! The cancellation at zero in the scalar Bose kernel Mellin
calculation for the logarithmic plane Fermi integral. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Complex Filter Real
open scoped _root_.Topology

/-- The scalar factor of Γ(s) in the Mellin transform of the logarithmic
plane correction after the sine transform. -/
def planeFermiScalarBracket (s : ℂ) : ℂ :=
  Complex.exp (-s*(Real.log (1/2:ℝ):ℂ))/24 +
    Complex.exp ((2-s)*(Real.log (1/2:ℝ):ℂ))/((s-1)*(s-2)) -
      riemannZeta (s-1) + riemannZeta s/2

private theorem riemann_zeta_neg_one_value : riemannZeta (-1:ℂ) = -(1/12:ℂ) := by
  have h := riemannZeta_neg_nat_eq_bernoulli' 1
  norm_num [bernoulli'_two] at h ⊢
  exact h

/-- The constant term cancels before taking the reciprocal Mellin limit. -/
theorem plane_fermi_scalar_bracket_zero : planeFermiScalarBracket 0 = 0 := by
  unfold planeFermiScalarBracket
  simp only [neg_zero,zero_mul,Complex.exp_zero,sub_zero,zero_sub,riemann_zeta_neg_one_value,riemannZeta_zero]
  have hE : Complex.exp (2*(Real.log (1/2:ℝ):ℂ)) = (1/4:ℂ) := by
    rw [show (2:ℂ)*(Real.log (1/2:ℝ):ℂ)=(Real.log (1/2:ℝ):ℂ)+(Real.log (1/2:ℝ):ℂ) by ring,
      Complex.exp_add,←Complex.ofReal_exp,Real.exp_log (by norm_num : (0:ℝ)<1/2)]
    norm_num
  rw [hE]
  norm_num

/-- Exact derivative of the scalar bracket at zero, including the
Riemann zeta constants. -/
theorem plane_fermi_scalar_bracket_derivative :
    (deriv planeFermiScalarBracket (0:ℂ)).re =
      (3+Real.log 4)/16 - (deriv riemannZeta (-1:ℂ)).re - Real.log (2*Real.pi)/4
        - Real.log (1/2)/24 := by
  let l : ℂ := (Real.log (1/2:ℝ):ℂ)
  have hF₁ : HasDerivAt (fun s : ℂ => Complex.exp (-s*l)) (-l) 0 := by
    simpa using (((hasDerivAt_id (0:ℂ)).neg).mul_const l).cexp
  have hE : Complex.exp (2*l)=(1/4:ℂ) := by
    rw [show (2:ℂ)*l=l+l by ring,Complex.exp_add]
    unfold l
    rw [←Complex.ofReal_exp,Real.exp_log (by norm_num : (0:ℝ)<1/2)]
    norm_num
  have hF₂ : HasDerivAt (fun s : ℂ => Complex.exp ((2-s)*l)) (-(1/4:ℂ)*l) 0 := by
    have h := (((hasDerivAt_const (0:ℂ) (2:ℂ)).sub (hasDerivAt_id (0:ℂ))).mul_const l).cexp
    simpa only [Pi.sub_apply,id_eq,sub_zero,hE,zero_sub,one_mul,neg_mul,←mul_neg] using h
  have hDen : HasDerivAt (fun s : ℂ => (s-1)*(s-2)) (-3) 0 := by
    have h := ((hasDerivAt_id (0:ℂ)).sub_const 1).mul
      ((hasDerivAt_id (0:ℂ)).sub_const 2)
    have he : (fun s : ℂ => (s-1)*(s-2)) =
        ((fun x : ℂ=>x-1)*(fun x : ℂ=>x-2)) := rfl
    rw [he]
    convert h using 1 <;> norm_num [id]
  have hZ₁ : HasDerivAt (fun s : ℂ => riemannZeta (s-1)) (deriv riemannZeta (-1:ℂ)) 0 := by
    have h := (differentiableAt_riemannZeta (s:=-1) (by norm_num)).hasDerivAt
    have h' : HasDerivAt riemannZeta (deriv riemannZeta (-1:ℂ)) ((fun z : ℂ=>z-1) 0) := by
      simpa only [zero_sub] using h
    have hf : HasDerivAt (fun z : ℂ=>z-1) 1 0 := (hasDerivAt_id (0:ℂ)).sub_const 1
    simpa only [Function.comp_def,mul_one] using h'.comp (0:ℂ) hf
  have hZ₂ := (differentiableAt_riemannZeta (s:=0) (by norm_num)).hasDerivAt
  have hD := (((hF₁.div_const 24).add (hF₂.div hDen (by norm_num))).sub hZ₁).add (hZ₂.div_const 2)
  have hD' : HasDerivAt planeFermiScalarBracket
      ((-l)/24 + (-l/8+3/16) - deriv riemannZeta (-1:ℂ) + deriv riemannZeta 0/2) 0 := by
    convert hD using 1
    · rfl
    · simp only [zero_sub,sub_zero,hE]
      ring
  rw [hD'.deriv,deriv_riemannZeta_zero]
  have hLog : Complex.log (2*(Real.pi:ℂ))=(Real.log (2*Real.pi):ℂ) := by
    rw [←Complex.ofReal_ofNat,←Complex.ofReal_mul,←Complex.ofReal_log (by positivity)]
  rw [hLog]
  unfold l
  have h : Real.log (1/2) = -(Real.log 4)/2 := by
    rw [one_div,Real.log_inv,show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    ring
  norm_cast
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,Complex.div_ofNat_re]
  rw [h]
  norm_num
  ring

end WP.V5.Stage1.RegularizedHeat
