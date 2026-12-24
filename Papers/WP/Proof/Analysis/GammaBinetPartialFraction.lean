import Papers.WP.Proof.Analysis.GammaBinetKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

noncomputable section
namespace WP.Analysis
open Real Complex

private def imaginaryBinetPoint (t : ℝ) : ℂ := (t / (2 * Real.pi) : ℝ) * Complex.I

private theorem imaginaryBinetPoint_mem (t : ℝ) (ht : 0 < t) :
    imaginaryBinetPoint t ∈ Complex.integerComplement := by
  apply UpperHalfPlane.coe_mem_integerComplement ⟨imaginaryBinetPoint t, ?_⟩
  change 0 < (((t / (2 * Real.pi) : ℝ) : ℂ) * Complex.I).im
  rw [Complex.mul_I_im, Complex.ofReal_re]
  exact div_pos ht (by positivity : 0 < 2 * Real.pi)

private theorem scaled_cotTerm_eq (t : ℝ) (ht : 0 < t) (n : ℕ) :
    Complex.I / (2 * (Real.pi : ℂ) * t) * cotTerm (imaginaryBinetPoint t) n =
      ((2 / (t ^ 2 + (2 * Real.pi * ((n : ℝ) + 1)) ^ 2) : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hd : (t ^ 2 + (2 * Real.pi * ((n : ℝ) + 1)) ^ 2 : ℝ) ≠ 0 := by positivity
  have hd' : ((t : ℂ) ^ 2 + (2 * (Real.pi : ℂ) * ((n : ℂ) + 1)) ^ 2) ≠ 0 := by
    exact_mod_cast hd
  rw [cotTerm_identity (imaginaryBinetPoint_mem t ht) n]
  have hprod : (imaginaryBinetPoint t + (n + 1)) * (imaginaryBinetPoint t - (n + 1)) =
      -((t : ℂ) ^ 2 + (2 * (Real.pi : ℂ) * ((n : ℂ) + 1)) ^ 2) / (2 * (Real.pi : ℂ)) ^ 2 := by
    unfold imaginaryBinetPoint
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [hprod]
  unfold imaginaryBinetPoint
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

private theorem scaled_cot_eq_kernel (t : ℝ) (ht : 0 < t) :
    Complex.I / (2 * (Real.pi : ℂ) * t) *
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * imaginaryBinetPoint t) -
        1 / imaginaryBinetPoint t) = (gammaBinetKernel t : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have he : (Real.exp t : ℂ) ≠ 0 := by exact_mod_cast Real.exp_ne_zero t
  have he1 : (Real.exp t : ℂ) - 1 ≠ 0 := by
    exact_mod_cast (ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)))
  have hione : 1 - (Real.exp t : ℂ)⁻¹ ≠ 0 := by
    rw [sub_ne_zero]
    intro hh
    exact he1 (sub_eq_zero.mpr (inv_eq_one.mp hh.symm))
  have harg : 2 * (Real.pi : ℂ) * Complex.I * imaginaryBinetPoint t = -(t : ℂ) := by
    unfold imaginaryBinetPoint
    push_cast
    field_simp
    ring_nf
    simp [Complex.I_sq]
  rw [Complex.cot_pi_eq_exp_ratio, harg, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    Real.exp_neg]
  unfold imaginaryBinetPoint gammaBinetKernel
  push_cast
  simp only [← Complex.ofReal_exp]
  field_simp
  ring

/-- The Binet kernel is a sum of positive rational functions, obtained from
Mathlib's Mittag–Leffler expansion of cotangent at a purely imaginary point. -/
theorem hasSum_gammaBinetKernel (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => 2 / (t ^ 2 + (2 * Real.pi * ((n : ℝ) + 1)) ^ 2))
      (gammaBinetKernel t) := by
  have hc := (summable_cotTerm (imaginaryBinetPoint_mem t ht)).hasSum
  rw [← cot_series_rep' (imaginaryBinetPoint_mem t ht)] at hc
  have hs := hc.mul_left (Complex.I / (2 * (Real.pi : ℂ) * t))
  rw [scaled_cot_eq_kernel t ht] at hs
  have hf : (fun n => Complex.I / (2 * (Real.pi : ℂ) * t) * cotTerm (imaginaryBinetPoint t) n) =
      (fun n : ℕ => ((2 / (t ^ 2 + (2 * Real.pi * ((n : ℝ) + 1)) ^ 2) : ℝ) : ℂ)) := by
    funext n
    exact scaled_cotTerm_eq t ht n
  rw [hf] at hs
  exact Complex.hasSum_ofReal.mp hs

/-- Positive partial-fraction expansion of the Binet kernel. -/
theorem gammaBinetKernel_eq_tsum (t : ℝ) (ht : 0 < t) :
    gammaBinetKernel t = ∑' n : ℕ, 2 / (t ^ 2 + (2 * Real.pi * ((n : ℝ) + 1)) ^ 2) :=
  (hasSum_gammaBinetKernel t ht).tsum_eq.symm

end WP.Analysis
