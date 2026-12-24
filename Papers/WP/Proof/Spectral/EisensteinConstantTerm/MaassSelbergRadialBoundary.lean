import Papers.WP.Proof.Spectral.EisensteinConstantTerm.RadialGreenIdentity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Radial cutoff boundary algebra for the trace of the normalized
incoming and outgoing cusp waves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open MeasureTheory Set
open scoped Interval

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

/-- Integrating the derivative of a cutoff square times the original
Wronskian yields its endpoint term. -/
theorem maass_selberg_cutoff_wronskian_boundary
    (a b : ℝ) (ξ ξ₁ : ℝ→ℝ) (W W₁ : ℝ→ℂ)
    (hξ : ∀ y∈uIcc a b, HasDerivAt ξ (ξ₁ y) y)
    (hW : ∀ y∈uIcc a b, HasDerivAt W (W₁ y) y)
    (hInt : IntervalIntegrable (fun y =>
      (↑(2*ξ y*ξ₁ y) : ℂ)*W y+(↑(ξ y)^2 : ℂ)*W₁ y) volume a b)
    (ha : ξ a=1) (hb : ξ b=0) :
    (∫ y in a..b, (↑(2*ξ y*ξ₁ y) : ℂ)*W y+(↑(ξ y)^2 : ℂ)*W₁ y) = -W a := by
  have hD (y : ℝ) (hy : y∈uIcc a b) :
      HasDerivAt (fun x => (↑(ξ x)^2 : ℂ)*W x)
        ((↑(2*ξ y*ξ₁ y) : ℂ)*W y+(↑(ξ y)^2 : ℂ)*W₁ y) y := by
    have hF := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y ((hξ y hy).pow 2)
    have h := hF.mul (hW y hy)
    convert h using 1
    · ext x
      simp [Complex.ofReal_pow]
    · simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Function.comp_apply,Pi.pow_apply,
        Complex.ofRealCLM_apply,Complex.ofReal_pow]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hInt,ha,hb]
  simp

/-- Differentiation of the two radial waves at a critical parameter.
The equal diagonal mass is the unitary scattering normalization. -/
theorem maass_selberg_wronskian_trace_derivative
    (s₀ L n c₀ : ℂ) (A C : ℂ→ℂ) (A₁ C₁ : ℂ)
    (hA : HasDerivAt A A₁ s₀) (hC : HasDerivAt C C₁ s₀) (hA₀ : A s₀=n) :
    let W (s : ℂ) :=
      (s+s₀-1)*n*Complex.exp ((s-s₀)*L)+
      (1-s-s₀)*A s*Complex.exp ((s₀-s)*L)+
      (s-s₀)*c₀*Complex.exp ((s+s₀-1)*L)+
      (s₀-s)*C s*Complex.exp ((1-s-s₀)*L)
    W s₀=0 ∧ HasDerivAt W
      ((2*s₀-1)*(2*n*L-A₁)+c₀*Complex.exp ((2*s₀-1)*L)-
        C s₀*Complex.exp ((1-2*s₀)*L)) s₀ := by
  dsimp only
  constructor
  · rw [hA₀]
    simp only [sub_self,Complex.exp_zero,mul_one,zero_mul,add_zero]
    ring
  · have h1 : HasDerivAt (fun s : ℂ => s+s₀-1) 1 s₀ :=
      ((hasDerivAt_id s₀).add_const s₀).sub_const 1
    have h2 : HasDerivAt (fun s : ℂ => 1-s-s₀) (-1) s₀ :=
      ((hasDerivAt_id s₀).const_sub 1).sub_const s₀
    have h3 : HasDerivAt (fun s : ℂ => s-s₀) 1 s₀ := (hasDerivAt_id s₀).sub_const s₀
    have h4 : HasDerivAt (fun s : ℂ => s₀-s) (-1) s₀ := (hasDerivAt_id s₀).const_sub s₀
    have hExp (f : ℂ→ℂ) (d : ℂ) (hf : HasDerivAt f d s₀) :
        HasDerivAt (fun s => Complex.exp (f s*L)) (Complex.exp (f s₀*L)*(d*L)) s₀ :=
      (Complex.hasDerivAt_exp _).comp s₀ (hf.mul_const L)
    have H1 := (h1.mul_const n).mul (hExp _ _ h3)
    have H2 := (h2.mul hA).mul (hExp _ _ h4)
    have H3 := (h3.mul_const c₀).mul (hExp _ _ h1)
    have H4 := (h4.mul hC).mul (hExp _ _ h2)
    convert ((H1.add H2).add H3).add H4 using 1
    simp only [Pi.mul_apply,hA₀]
    rw [show s₀+s₀-1=2*s₀-1 by ring,show 1-s₀-s₀=1-2*s₀ by ring]
    simp only [sub_self,zero_mul,Complex.exp_zero,one_mul,mul_one,add_zero]
    ring

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
