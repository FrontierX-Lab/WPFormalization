import Papers.WP.Proof.HigherOrder.V5GaussianOriginWeightBounds
import Papers.WP.Proof.HigherOrder.V5GaussianMarkedMixedIdentity
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter Asymptotics
open scoped Topology

def originInverseWeight (N:ℕ) (x:ℝ) : ℝ := (Real.sqrt (Psi x)^N)⁻¹

lemma origin_inverse_weight_mono (n N:ℕ) (hn:n  ≤  N) :
    originInverseWeight n =O[𝓝[>] (0:ℝ)] originInverseWeight N := by
  apply IsBigO.of_bound 1
  filter_upwards [origin_small_positive_mean] with x hx
  have hs:0 < Real.sqrt (Psi x) := Real.sqrt_pos.mpr hx.2.1
  have hs1:Real.sqrt (Psi x)  ≤  1 := Real.sqrt_le_one.mpr hx.2.2.le
  have hpw := pow_le_pow_of_le_one hs.le hs1 hn
  have hi := one_div_le_one_div_of_le (pow_pos hs N) hpw
  simpa only [originInverseWeight,one_mul,Real.norm_eq_abs,abs_inv,
    abs_of_pos (pow_pos hs n),abs_of_pos (pow_pos hs N),one_div] using hi

lemma mixed_marked_term_origin_bound (P:PsiTheory) (p:ℕ) (hp:1  ≤  p) (n m s N:ℕ)
    (hs:s  ≤  m/2) (hspos:1  ≤  s) (hdegree:n+m  ≤  N+2) :
    (fun x:ℝ => ((euler^[m-2*s]) (fun t=>markedCoefficient P p s (inverseY t))) x/
      ((m-2*s).factorial*(Real.sqrt (euler Psi x))^(m-2*s))*
      shiftedGaussianR (m-2*s) (extractionExpPolynomial p x n))
      =O[𝓝[>] (0:ℝ)] originInverseWeight N := by
  have hm:2*s  ≤  m := by omega
  have hprod := (marked_taylor_origin_weight P p hp s (m-2*s)).mul
    (gaussian_moment_origin_weight p hp n (m-2*s))
  have hp' : (fun x:ℝ => ((euler^[m-2*s]) (fun t=>markedCoefficient P p s (inverseY t))) x/
      ((m-2*s).factorial*(Real.sqrt (euler Psi x))^(m-2*s))*
      shiftedGaussianR (m-2*s) (extractionExpPolynomial p x n))
      =O[𝓝[>] (0:ℝ)] originInverseWeight (m-2*s+n) := by
    convert hprod using 1
    ext x
    simp only [originInverseWeight,pow_add,mul_inv]
  exact hp'.trans (origin_inverse_weight_mono _ N (by omega))

lemma marked_gaussian_mixed_origin_bound (P:PsiTheory) (p:ℕ) (hp:1  ≤  p) (n m N:ℕ)
    (hm:1  ≤  m) (hdegree:n+m  ≤  N+2) :
    (fun x:ℝ => gaussianFunctional (extractionExpPolynomial p x n*markedTaylorPolynomial P p x m))
      =O[𝓝[>] (0:ℝ)] originInverseWeight N := by
  classical
  let F (s:ℕ) (x:ℝ) : ℝ :=
    ((euler^[m-2*s]) (fun t=>markedCoefficient P p s (inverseY t))) x/
      ((m-2*s).factorial*(Real.sqrt (euler Psi x))^(m-2*s))*
      shiftedGaussianR (m-2*s) (extractionExpPolynomial p x n)
  have he : (fun x:ℝ => gaussianFunctional (extractionExpPolynomial p x n*markedTaylorPolynomial P p x m))=
      ∑ s∈Finset.range (m/2+1),F s := by
    funext x
    simpa only [Finset.sum_apply,F] using gaussian_functional_marked_mixed P p n m x
  rw [he]
  apply IsBigO.sum
  intro s hs
  by_cases hs0:s=0
  · subst s
    have hz:F 0=fun _=>0 := by
      funext x
      have hL:(fun t:ℝ=>markedCoefficient P p 0 (inverseY t))=fun _=>1 := by funext t;simp
      dsimp only [F]
      rw [hL]
      simp only [Nat.mul_zero,Nat.sub_zero,euler_iterated_one m hm,zero_div,zero_mul]
    rw [hz]
    exact isBigO_zero _ _
  · exact mixed_marked_term_origin_bound P p hp n m s N
      (by have hh:=Finset.mem_range.mp hs;omega) (by omega) hdegree
end WP.HigherOrder.V5
