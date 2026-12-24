import Papers.WP.Proof.External.WeilPeterssonGeometry
import Papers.WP.Proof.Volumes.BoundaryPolynomial
import Mathlib.Data.Nat.Choose.Multinomial

/-! Expand the physical shifted cohomology class before any geometric
comparison with an actual moduli measure. The Liouville factorial and the
literal boundary coefficients use the original physical boundary lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped BigOperators

namespace WP.External

universe u
variable {g n : ℕ} (D : DMClasses.{u} g n)

private theorem physical_shifted_class_term (L : Fin n → ℝ) (m : ℕ) (d : Fin n → ℕ) :
    D.integral (D.wpClass^m * ∏ i, (((L i)^2/2) • D.psi i)^(d i)) =
      ((2*Real.pi^2)^m * ∏ i, ((L i)^2/2)^(d i)) * mixedIntegral D m d := by
  have hClass :
      D.wpClass^m * ∏ i, (((L i)^2/2) • D.psi i)^(d i) =
        ((2*Real.pi^2)^m * ∏ i, ((L i)^2/2)^(d i)) • (D.kappa₁^m * ∏ i, D.psi i^(d i)) := by
    rw [D.wolpert]
    simp only [Algebra.smul_def,mul_pow,Finset.prod_mul_distrib, ← map_pow,← map_prod]
    simp only [map_mul]
    ac_rfl
  rw [hClass, map_smul, smul_eq_mul, mixedIntegral]

/-- The exact normalized top power of the physical shifted class,
with the zeroth exponent of the unshifted form recovered from total degree. -/
theorem physical_shifted_class_integral_eq (L : Fin n → ℝ) :
    D.integral ((D.wpClass + ∑ i, (((L i)^2/2) • D.psi i))^(dimension g n)) /
      (dimension g n).factorial =
      ∑ d ∈ degreeTuples g n,
        let m := dimension g n - ∑ i, d i
        ((2*Real.pi^2)^m * mixedIntegral D m d / m.factorial) *
        ∏ i, ((L i)^2/2)^(d i)/(d i).factorial := by
  classical
  let N := dimension g n
  let a : Fin (n+1) → D.Carrier := Fin.cons D.wpClass (fun i => ((L i)^2/2) • D.psi i)
  have ha : ∑ i, a i = D.wpClass + ∑ i, (((L i)^2/2) • D.psi i) := by
    rw [Fin.sum_univ_succ]
    rfl
  rw [← ha, Finset.sum_pow_eq_sum_piAntidiag, map_sum, Finset.sum_div]
  symm
  refine Finset.sum_bij (s := degreeTuples g n)
    (t := Finset.piAntidiag (Finset.univ : Finset (Fin (n+1))) N)
    (fun (d : Fin n → ℕ) _ => (Fin.cons (N - ∑ i, d i) d : Fin (n+1) → ℕ)) ?_ ?_ ?_ ?_
  · intro d hd
    have hd' := (mem_degreeTuples_iff g n d).mp hd
    rw [Finset.mem_piAntidiag]
    refine ⟨?_,by simp⟩
    simpa [Fin.sum_univ_succ] using Nat.sub_add_cancel hd'
  · intro d _ e _ h
    funext i
    simpa using congrFun h i.succ
  · intro e he
    let d (i : Fin n) := e i.succ
    have hE := (Finset.mem_piAntidiag.mp he).1
    rw [Fin.sum_univ_succ] at hE
    have hE' : e 0 + ∑ i, d i = N := hE
    refine ⟨d,(mem_degreeTuples_iff g n d).mpr (by omega),?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have : N - ∑ i, d i = e 0 := by omega
      simpa using this
    · rfl
  · intro d hd
    let m := N - ∑ i, d i
    let e : Fin (n+1) → ℕ := Fin.cons m d
    let b : ℝ := Nat.multinomial (Finset.univ : Finset (Fin (n+1))) e
    have hTot : m + ∑ i, d i = N := Nat.sub_add_cancel ((mem_degreeTuples_iff g n d).mp hd)
    have hCoef : ((m.factorial : ℝ) * ∏ i, ((d i).factorial : ℝ))*b = (N.factorial : ℝ) := by
      have hSpec := Nat.multinomial_spec (Finset.univ : Finset (Fin (n+1))) e
      rw [Fin.prod_univ_succ,Fin.sum_univ_succ] at hSpec
      simp only [e, Fin.cons_zero,Fin.cons_succ,hTot] at hSpec
      dsimp only [b, e]
      exact_mod_cast hSpec
    have hPairing :
        D.integral ((b : ℝ) • (∏ j, a j^(e j))) =
          b * (((2*Real.pi^2)^m * ∏ i, ((L i)^2/2)^(d i)) * mixedIntegral D m d) := by
      rw [map_smul,smul_eq_mul,Fin.prod_univ_succ]
      change b * D.integral (D.wpClass^m * ∏ i, (((L i)^2/2) • D.psi i)^(d i)) = _
      rw [physical_shifted_class_term D L]
    have hCast :
        (Nat.multinomial (Finset.univ : Finset (Fin (n+1))) e : D.Carrier) *
          (∏ j, a j^(e j)) = (b : ℝ) • (∏ j, a j^(e j)) := by
      rw [Algebra.smul_def]
      simp [b]
    change _ = D.integral ((Nat.multinomial (Finset.univ : Finset (Fin (n+1))) e :
      D.Carrier) * (∏ j, a j^(e j))) / (N.factorial : ℝ)
    rw [hCast,hPairing,Finset.prod_div_distrib, ← hCoef]
    have hb : b ≠ 0 := by
      dsimp only [b]
      exact_mod_cast (Nat.multinomial_pos (Finset.univ : Finset (Fin (n+1))) e).ne'
    have hProd : ∏ i, ((d i).factorial : ℝ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (Nat.factorial_pos (d i)).ne')
    have hm : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
    change ((2*Real.pi^2)^m * mixedIntegral D m d / (m.factorial : ℝ)) * _ = _
    field_simp [hb,hProd,hm]

private theorem physical_boundary_monomial_normalization (L : ℝ) (d : ℕ) :
    (oddFactorial d : ℝ) * (4:ℝ)^d * (L^(2*d)/((4:ℝ)^d*(2*d+1).factorial)) =
      (L^2/2)^d/(d.factorial : ℝ) := by
  have hF : (d.factorial : ℝ) * (oddFactorial d : ℝ) * (2:ℝ)^d =
      ((2*d+1).factorial : ℝ) := by
    exact_mod_cast WP.Analysis.oddFactorial_factorial d
  rw [pow_mul, div_pow, ← hF]
  have ho : (oddFactorial d : ℝ) ≠ 0 := by exact_mod_cast (oddFactorial_pos d).ne'
  field_simp [ho]

/-- The physical shifted class, integrated in the same original
intersection algebra, gives the exact frozen boundary-volume polynomial. -/
theorem physical_shifted_class_integral_eq_boundary_polynomial
    (h : Stable g n) (L : Fin n → ℝ) :
    D.integral ((D.wpClass + ∑ i, (((L i)^2/2) • D.psi i))^(dimension g n)) /
      (dimension g n).factorial =
      ∑ d ∈ degreeTuples g n, geometricBracket D d *
        ∏ i, L i^(2*d i)/((4 : ℝ)^(d i)*(2*d i+1).factorial) := by
  rw [physical_shifted_class_integral_eq]
  apply Finset.sum_congr rfl
  intro d hd
  have hDegree := (mem_degreeTuples_iff g n d).mp hd
  rw [geometricBracket, ite_eq_left ⟨h,hDegree⟩]
  let m := dimension g n - ∑ i, d i
  dsimp only
  have hMonomial :
      ((∏ i, (oddFactorial (d i) : ℝ)) * (4:ℝ)^(∑ i, d i)) *
        (∏ i, L i^(2*d i)/((4 : ℝ)^(d i)*(2*d i+1).factorial)) =
      ∏ i, ((L i)^2/2)^(d i)/(d i).factorial := by
    rw [← Finset.prod_pow_eq_pow_sum]
    simp_rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => physical_boundary_monomial_normalization (L i) (d i))
  let K : ℝ := (2*Real.pi^2)^m * mixedIntegral D m d / m.factorial
  change K * (∏ i, ((L i)^2/2)^(d i)/(d i).factorial) =
    (∏ i, (oddFactorial (d i) : ℝ)) * (4:ℝ)^(∑ i, d i) *
      (2*Real.pi^2)^m * (mixedIntegral D m d / m.factorial) *
      (∏ i, L i^(2*d i)/((4 : ℝ)^(d i)*(2*d i+1).factorial))
  rw [← hMonomial]
  dsimp only [K]
  ring

end WP.External
