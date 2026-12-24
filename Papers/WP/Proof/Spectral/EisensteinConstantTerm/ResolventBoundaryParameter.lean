import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The explicit right-half-plane parameters above and below the real
continuous spectrum of the original Laplacian. -/

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

/-- The right representative of `x - i ε` under `s ↦ s(1-s)`. -/
def rightLowerBoundaryParameter (x ε : ℝ) : ℂ :=
  let a := x-1/4
  let d := Real.sqrt (a^2+ε^2)
  (1/2 : ℂ)+(Real.sqrt ((d-a)/2) : ℂ)+(Real.sqrt ((d+a)/2) : ℂ)*Complex.I

theorem right_lower_boundary_parameter_continuous :
    Continuous (fun p : ℝ × ℝ => rightLowerBoundaryParameter p.1 p.2) := by
  unfold rightLowerBoundaryParameter
  fun_prop

/-- The right branch has positive imaginary part and gives the original
lower nonreal resolvent parameter exactly. -/
theorem right_lower_boundary_parameter_spec {x ε : ℝ} (hx : 1/4<x) (he : 0<ε) :
    let s := rightLowerBoundaryParameter x ε
    1/2<s.re ∧ 0<s.im ∧ s*(1-s)=(x:ℂ)-Complex.I*(ε:ℂ) := by
  let a := x-1/4
  let d := Real.sqrt (a^2+ε^2)
  let u := Real.sqrt ((d-a)/2)
  let v := Real.sqrt ((d+a)/2)
  let s := rightLowerBoundaryParameter x ε
  have ha : 0<a := sub_pos.mpr hx
  have ha₂ : Real.sqrt (a^2)=a := Real.sqrt_sq ha.le
  have hd : a<d := by
    rw [←ha₂]
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith only [sq_pos_of_pos he]
  have hd₂ : d^2=a^2+ε^2 := Real.sq_sqrt (by positivity)
  have hu : 0<u := Real.sqrt_pos.2 (by linarith)
  have hv : 0<v := Real.sqrt_pos.2 (by linarith)
  have hu₂ : u^2=(d-a)/2 := Real.sq_sqrt (by linarith)
  have hv₂ : v^2=(d+a)/2 := Real.sq_sqrt (by linarith)
  have hUV₂ : (2*(u*v))^2=ε^2 := by
    rw [mul_pow,mul_pow,hu₂,hv₂]
    nlinarith only [hd₂]
  have hUV : 2*(u*v)=ε := (sq_eq_sq₀ (by positivity) he.le).mp hUV₂
  have hRe : s.re=1/2+u := by norm_num [s,rightLowerBoundaryParameter,u,d,a,Complex.add_re,Complex.mul_re]
  have hIm : s.im=v := by norm_num [s,rightLowerBoundaryParameter,v,d,a,Complex.add_im,Complex.mul_im]
  change 1/2<s.re ∧ 0<s.im ∧ _
  refine ⟨by rw [hRe]; linarith,by rw [hIm]; exact hv,?_⟩
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      zero_sub,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul]
    rw [hRe,hIm]
    nlinarith only [hu₂,hv₂,show a=x-1/4 from rfl]
  · simp only [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      zero_sub,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,zero_sub,one_mul,zero_add]
    rw [hRe,hIm]
    nlinarith only [hUV]

/-- At zero imaginary energy the lower right branch meets the positive
critical Eisenstein parameter. -/
theorem right_lower_boundary_parameter_zero {x : ℝ} (hx : 1/4<x) :
    rightLowerBoundaryParameter x 0=(1/2:ℂ)+(Real.sqrt (x-1/4):ℂ)*Complex.I := by
  simp only [rightLowerBoundaryParameter,zero_pow (by decide : (2:ℕ)≠0),add_zero,
    Real.sqrt_sq (sub_nonneg.mpr hx.le),sub_self,zero_div,Real.sqrt_zero,Complex.ofReal_zero,add_zero]
  rw [show (x-1/4+(x-1/4))/2=x-1/4 by ring]

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
