import Papers.WP.Proof.HigherOrder.ShiftedDilaton
import Papers.WP.Proof.Analysis.RealKernelRoot
import Papers.WP.Proof.Comparison.V5Foundations.ActualHarmonicModelScaling
import Papers.WP.Proof.Geometry.Bridge
import Papers.WP.Proof.HigherOrder.V5ComplexBoundaryVolumeReal
import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.External.WeilPeterssonGeometry

/-! Physical boundary lengths are L, not half lengths. The complex continuation
below is the actual finite cohomological polynomial of the existing G. No
complex-length moduli space or new arbitrary volume function is introduced. -/
noncomputable section
open Set
open scoped BigOperators
universe u v
namespace WP.V5.Task2.HigherOrder.Repr
open WP

/-- The exact physical-length WP volume polynomial, evaluated at complex lengths. -/
def complexBoundaryVolume {P : PsiTheory} (G : External.WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (L : Fin n → ℂ) : ℂ :=
  ∑ d ∈ degreeTuples g n, (External.geometricBracket (G.classes g n) d:ℂ)*
    ∏ i, L i^(2*d i)/((4:ℂ)^(d i)*((2*d i+1).factorial:ℂ))

/-- This identifies the finite polynomial with the actual WP measure only on
its existing real nonnegative-length domain; complex evaluation is continuation. -/
theorem complexBoundaryVolume_real {P : PsiTheory}
    (G : External.WeilPeterssonGeometry.{u,v} P) (g n : ℕ) (hs : Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    complexBoundaryVolume G g n (fun i => (L i:ℂ)) = (External.wpVolume G g n L:ℂ) := by
  exact WP.HigherOrder.V5.complexBoundaryVolume_real_proved G g n hs L hL

private def imaginaryBoundaryLength : ℂ := ((2*Real.pi : ℝ) : ℂ)*Complex.I

private def dilatonPolynomialWeight (d : ℕ) : ℝ :=
  if 1 ≤ d then
    ((iteratedDeriv d X 0).re * (Real.pi^2/2)^(d-1) / (oddFactorial d : ℝ))
  else 0

-- At the physical imaginary length the factorial ratio is the shifted-dilaton weight.
private lemma deriv_physical_monomial (d : ℕ) :
    deriv (fun L : ℂ => L^(2*d)/((4:ℂ)^d*((2*d+1).factorial:ℂ))) imaginaryBoundaryLength =
      (imaginaryBoundaryLength/4) * (dilatonPolynomialWeight d:ℂ) := by
  rcases d with _ | k
  · simp [dilatonPolynomialWeight]
  rw [deriv_div_const, deriv_pow_field]
  have hcast : ((-1:ℂ)^k/(k.factorial:ℂ)) =
      Complex.ofReal ((-1:ℝ)^k/(k.factorial:ℝ)) := by push_cast; rfl
  have hRe : ((iteratedDeriv (k+1) X 0).re : ℂ) = (-1:ℂ)^k/(k.factorial:ℂ) := by
    rw [iteratedDeriv_X_succ_zero, hcast, Complex.ofReal_re]
  have hsq : imaginaryBoundaryLength ^ 2 = (-1:ℂ)*(4*(Real.pi:ℂ)^2) := by
    unfold imaginaryBoundaryLength
    push_cast
    rw [mul_pow, Complex.I_sq]
    ring
  have hPower : imaginaryBoundaryLength ^ (2*(k+1)-1) =
      (-1:ℂ)^k * ((4:ℂ)^k * ((Real.pi:ℂ)^2)^k) * imaginaryBoundaryLength := by
    rw [show 2*(k+1)-1=2*k+1 by omega, pow_succ, pow_mul, hsq, mul_pow, mul_pow]
  simp only [dilatonPolynomialWeight, Nat.le_add_left, ite_true,
    Nat.add_sub_cancel, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_natCast, hRe]
  rw [hPower, ← WP.Analysis.oddFactorial_factorial, Nat.factorial_succ, div_pow]
  rw [pow_succ (4:ℂ) k, pow_succ (2:ℂ) k]
  push_cast
  have hF : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hB : (oddFactorial (k+1):ℂ) ≠ 0 := by exact_mod_cast oddFactorial_ne_zero (k+1)
  have hk : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp [hF,hB,hk]

private theorem physical_polynomial_one_boundary {P : PsiTheory}
    (G : External.WeilPeterssonGeometry.{u,v} P) (g : ℕ) (hg : 2 ≤ g) (L : ℂ) :
    complexBoundaryVolume G g 1 (fun _ => L) =
      ∑ d ∈ Finset.range (dimension g 1 + 1),
        ((4:ℂ)^dimension g 1*(normalized P g [d] 0:ℂ))*
          (L^(2*d)/((4:ℂ)^d*((2*d+1).factorial:ℂ))) := by
  classical
  have hs : Stable g 1 := by unfold Stable; omega
  have hMem (d : Fin 1 → ℕ) : d ∈ degreeTuples g 1 ↔ d 0 ≤ dimension g 1 := by
    constructor
    · intro h
      have hC := (Finset.mem_filter.mp h).2
      simpa only [Fin.sum_univ_one] using hC
    · intro h
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_image.mpr
        refine ⟨fun _ => ⟨d 0, by omega⟩, Finset.mem_univ _, ?_⟩
        funext i
        exact congrArg d (Subsingleton.elim (0 : Fin 1) i)
      · simpa only [Fin.sum_univ_one] using h
  unfold complexBoundaryVolume
  refine Finset.sum_bij' (fun d _ => d 0) (fun n _ _ => n) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((hMem d).1 hd))
  · intro d hd
    exact (hMem _).2 (Nat.le_of_lt_succ (Finset.mem_range.mp hd))
  · intro d hd
    funext i
    exact congrArg d (Subsingleton.elim (0 : Fin 1) i)
  · intro d hd
    rfl
  · intro d hd
    have hfinite := (hMem d).1 hd
    have hdim : (List.ofFn d).sum ≤ dimension g (List.ofFn d).length := by
      simpa [List.ofFn_succ] using hfinite
    have hmodel := WP.Geometry.geometricBracket_eq_model P G.toIntersectionRealization g 1 d hs
      (by simpa only [Fin.sum_univ_one] using hfinite)
    rw [hmodel, WP.V5.FoundationsProof.mixedBracket_normalized_zero_scaling P g _ hdim]
    simp [List.ofFn_succ]

/-- Do--Norbury's dilaton specialization, in exactly the physical-length convention
used by the paper. The unmarked pair must be stable, hence g>=2. -/
theorem complex_dilaton_volume_polynomial {P : PsiTheory}
    (G : External.WeilPeterssonGeometry.{u,v} P) (g : ℕ) (hg : 2 ≤ g) :
    deriv (fun L : ℂ => complexBoundaryVolume G g 1 (fun _ => L))
        ((2*Real.pi:ℝ)*Complex.I) =
      ((2*Real.pi:ℝ)*Complex.I)*((2*(g:ℝ)-2):ℂ)*(External.cuspVolume G g 0:ℂ) := by
  have hs : Stable g 0 := by unfold Stable; omega
  have hdimension : dimension g 1 = dimension g 0 + 1 := by unfold dimension; omega
  have hcusp : External.cuspVolume G g 0 =
      (4:ℝ)^dimension g 0 * normalized P g [] 0 := by
    rw [WP.Geometry.cuspVolume_eq_volumeModel P G g 0 hs]
    change mixedBracket P g [] = _
    simpa using WP.V5.FoundationsProof.mixedBracket_normalized_zero_scaling P g [] (by simp)
  have hshift := shifted_dilaton_proof P g 0 hs 0 ⟨le_rfl, y₀_pos⟩
  have hcomplexity : (complexity g 0 : ℝ) = 2*(g:ℝ)-2 := by
    unfold complexity
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcomplexity] at hshift
  simp only [Nat.zero_add, List.replicate_zero, a_zero, one_mul, r_zero_parameter] at hshift
  have hsum : (∑ d ∈ Finset.range (dimension g 1 + 1),
      dilatonPolynomialWeight d * normalized P g [d] 0) = (2*(g:ℝ)-2)*normalized P g [] 0 := by
    rw [hshift]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h : 1 ≤ k <;> simp [dilatonPolynomialWeight, h]
  have hsComplex := congrArg (Complex.ofReal : ℝ → ℂ) hsum
  push_cast at hsComplex
  change _ = imaginaryBoundaryLength * ((2*(g:ℝ)-2):ℂ) * (External.cuspVolume G g 0:ℂ)
  simp_rw [physical_polynomial_one_boundary G g hg]
  have hh (k : ℕ) (_ : k ∈ Finset.range (dimension g 1 + 1)) :
      DifferentiableAt ℂ (fun L : ℂ =>
        ((4:ℂ)^dimension g 1*(normalized P g [k] 0:ℂ)) *
          (L^(2*k)/((4:ℂ)^k*((2*k+1).factorial:ℂ)))) imaginaryBoundaryLength := by fun_prop
  change deriv _ imaginaryBoundaryLength = _
  rw [deriv_fun_sum hh]
  simp_rw [deriv_const_mul_field, deriv_physical_monomial, hdimension]
  rw [hcusp]
  push_cast
  calc
    _ = ((4:ℂ)^dimension g 0 * imaginaryBoundaryLength) *
          ∑ k ∈ Finset.range (dimension g 0+1+1),
            (dilatonPolynomialWeight k:ℂ)*(normalized P g [k] 0:ℂ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [pow_succ]
        ring
    _ = _ := by
      rw [← hdimension, hsComplex]
      ring

end WP.V5.Task2.HigherOrder.Repr
