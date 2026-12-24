import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.PSeries

/-! The half-integer expansion needed for the real Abel spectrum at the origin. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
-- The cotangent expansion and the convergence lemmas share an increased limit.
set_option linter.style.setOption false

namespace WP.V5.Spectral.ActualTraceDeterministic
open Set

private def halfInteger (j : ℕ) : ℝ := (j:ℝ)+1/2

private def halfLorentz (r : ℝ) (j : ℕ) : ℝ := r/(halfInteger j^2+r^2)

private theorem half_lorentz_summable (r : ℝ) : Summable (halfLorentz r) := by
  apply Summable.of_norm
  have hP : Summable (fun j : ℕ => ((j:ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
  have hN : Summable (fun j : ℕ => (4*|r|)*(((j+1:ℕ):ℝ)^2)⁻¹) :=
    ((summable_nat_add_iff (f:=fun j : ℕ => ((j:ℝ)^2)⁻¹) 1).2 hP).mul_left _
  apply hN.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
  have hPos : 0 < halfInteger j := by unfold halfInteger; positivity
  have hPt : (((j+1:ℕ):ℝ)) ≤ 2*halfInteger j := by
    unfold halfInteger
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) j]
  have hDen : 0 < halfInteger j^2+r^2 := by positivity
  simp only [halfLorentz,Real.norm_eq_abs,abs_div,abs_of_pos hDen]
  calc
    _ ≤ |r| / (halfInteger j^2) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (le_add_of_nonneg_right (sq_nonneg _))
    _ = (4*|r|) / ((2*halfInteger j)^2) := by field_simp; norm_num
    _ ≤ _ := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hPt 2)

private theorem tanh_exp_neg_ratio (x : ℝ) :
    Real.tanh x = (1-Real.exp (-2*x))/(1+Real.exp (-2*x)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hA : Real.exp (-(x*2))*Real.exp x = Real.exp (-x) := by
    rw [← Real.exp_add,show -(x*2)+x = -x by ring]
  have h1 : Real.exp x+Real.exp (-x) ≠ 0 := (by positivity : 0 < Real.exp x+Real.exp (-x)).ne'
  have h2 : 1+Real.exp (-2*x) ≠ 0 := (by positivity : 0 < 1+Real.exp (-2*x)).ne'
  field_simp [h1,h2]
  nlinarith only [hA]

set_option maxHeartbeats 2000000 in
-- The cotangent expansion on the half-integer line is evaluated in components.
private theorem cot_half_line_im (r : ℝ) :
    (Complex.cot ((Real.pi:ℂ)*((1/2:ℂ)+(r:ℂ)*Complex.I))).im =
      -Real.tanh (Real.pi*r) := by
  let z : ℂ := (1/2:ℂ)+(r:ℂ)*Complex.I
  let e := Real.exp (-2*(Real.pi*r))
  have hE : Complex.exp (2*(Real.pi:ℂ)*Complex.I*z) = -(e:ℂ) := by
    have hV : 2*(Real.pi:ℂ)*Complex.I*z = ((-2*(Real.pi*r):ℝ):ℂ) + (Real.pi:ℂ)*Complex.I := by
      unfold z
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hV,Complex.exp_add,Complex.exp_pi_mul_I,← Complex.ofReal_exp]
    simp [e]
  change (Complex.cot ((Real.pi:ℂ)*z)).im = _
  rw [Complex.cot_pi_eq_exp_ratio,hE,tanh_exp_neg_ratio]
  have hD : 0 < 1+e := by unfold e; positivity
  change ((-(e:ℂ)+1)/(Complex.I*(1-(-(e:ℂ))))).im = -((1-e)/(1+e))
  have hNum : -(e:ℂ)+1 = ((1-e:ℝ):ℂ) := by push_cast; ring
  have hDen : 1-(-(e:ℂ)) = ((1+e:ℝ):ℂ) := by push_cast; ring
  rw [hNum,hDen]
  have hRe : (Complex.I*((1+e:ℝ):ℂ)).re = 0 := by simp [Complex.mul_re]
  have hIm : (Complex.I*((1+e:ℝ):ℂ)).im = 1+e := by simp [Complex.mul_im]
  rw [Complex.div_im,Complex.normSq_apply,hRe,hIm]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
  field_simp [hD.ne']
  ring

set_option maxHeartbeats 2000000 in
-- The half-integer sum rearranges the paired terms of the cotangent expansion.
/-- The half-integer Lorentzian series is the exact original hyperbolic tangent. -/
theorem half_integer_cotangent_sum (r : ℝ) :
    2*(∑' j : ℕ, r/(((j:ℝ)+1/2)^2+r^2)) = Real.pi*Real.tanh (Real.pi*r) := by
  let z : ℂ := (1/2:ℂ)+(r:ℂ)*Complex.I
  have hZ : z ∈ Complex.integerComplement := by
    change z ∉ Set.range (fun n : ℤ => (n:ℂ))
    rintro ⟨n,hn⟩
    have hRe : (n:ℝ) = 1/2 := by
      have h := congrArg Complex.re hn
      simpa [z,Complex.mul_re] using h
    have h := show (↑(2*n):ℝ)=1 by push_cast; linarith
    have h' : 2*n = (1:ℤ) := by exact_mod_cast h
    omega
  have hs := summable_cotTerm hZ
  have hIm := congrArg Complex.im (cot_series_rep' hZ)
  have hSum : Summable fun j : ℕ => 1/(z-(j+1)) + 1/(z+(j+1)) := hs
  change ((Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*z)-1/z).im =
    Complex.imCLM (∑' j : ℕ, (1/(z-(j+1)) + 1/(z+(j+1)))) at hIm
  rw [Complex.imCLM.map_tsum hSum] at hIm
  have hInvIm (x y : ℝ) : (1/((x:ℂ)+(y:ℂ)*Complex.I)).im = -y/(x^2+y^2) := by
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]
  have hOne : (1/z).im = -halfLorentz r 0 := by
    change (1/((1/2:ℂ)+(r:ℂ)*Complex.I)).im = _
    rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num, hInvIm]
    norm_num [halfLorentz,halfInteger,neg_div]
  have hPair (j : ℕ) :
      Complex.imCLM (1/(z-(j+1)) + 1/(z+(j+1))) =
        -halfLorentz r j - halfLorentz r (j+1) := by
    change (1/(z-(j+1)) + 1/(z+(j+1))).im = _
    have hFm : z-(j+1) = ((-halfInteger j:ℝ):ℂ)+(r:ℂ)*Complex.I := by
      unfold z halfInteger
      push_cast
      ring
    have hFp : z+(j+1) = ((halfInteger (j+1):ℝ):ℂ)+(r:ℂ)*Complex.I := by
      unfold z halfInteger
      push_cast
      ring
    rw [Complex.add_im,hFm,hFp,hInvIm,hInvIm,neg_sq]
    unfold halfLorentz
    ring
  have hCot : (Complex.cot ((Real.pi:ℂ)*z)).im = -Real.tanh (Real.pi*r) := cot_half_line_im r
  simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    hCot,hOne,hPair] at hIm
  have hS := half_lorentz_summable r
  have hTail := (summable_nat_add_iff (f:=halfLorentz r) 1).2 hS
  rw [hS.neg.tsum_sub hTail,tsum_neg] at hIm
  have hShift := hS.tsum_eq_zero_add
  change 2 * (∑' j : ℕ, halfLorentz r j) = _
  linarith only [hIm,hShift]

end WP.V5.Spectral.ActualTraceDeterministic
