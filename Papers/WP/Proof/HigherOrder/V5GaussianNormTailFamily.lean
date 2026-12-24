import Papers.WP.Proof.HigherOrder.V5GaussianNormPolynomialTail

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis WP.Analysis.V5
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma gaussian_gevrey_one_polynomial_norm_tail_family (f : ℕ → ℂ → ℂ) (C B R τ h : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hR : 0 < R) (hτ : 0 < τ) (hh : 0 < h)
    (hf : ∀ s, DifferentiableOn ℂ (f s) (Metric.closedBall 0 R))
    (hbound : ∀ s w, w ∈ Metric.sphere (0:ℂ) R → ‖f s w‖ ≤ C*B^s*(s.factorial:ℝ))
    (K : ℕ) (hwindow : B*((K:ℝ)+1)/h ≤ 1/2) (hsmall : 8*((K:ℝ)+1) ≤ h) :
    (Real.sqrt h/(2*Real.pi))*
      (∑ s ∈ Finset.range (K+1),h⁻¹^s*
        ∫ w : ℝ in {w : ℝ | τ ≤ |w|},Real.exp (-h*w^2/2)*
          ‖gaussianTaylor (f s) (2*(K-s+1)) w‖) ≤
      4*C*Real.sqrt (8*Real.pi)*(2*max 1 R⁻¹)^(2*(K+1))*Real.exp (-h*τ^2/4) := by
  let D : ℝ := 2*max 1 R⁻¹
  let A : ℝ := 2*C*D^(2*(K+1))*Real.exp (-h*τ^2/4)*Real.sqrt (8*Real.pi)
  let e : ℕ → ℝ := fun s => B^s*(s.factorial:ℝ)/h^s
  let I : ℕ → ℝ := fun s => ∫ w : ℝ in {w : ℝ | τ ≤ |w|},Real.exp (-h*w^2/2)*
    ‖gaussianTaylor (f s) (2*(K-s+1)) w‖
  have hD : 1 ≤ D := by dsimp [D]; linarith only [le_max_left (1:ℝ) R⁻¹]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hIn (s : ℕ) : 0 ≤ I s := integral_nonneg (fun _ => by positivity)
  have hterm (s : ℕ) (hs : s ∈ Finset.range (K+1)) :
      Real.sqrt h*(h⁻¹^s*I s) ≤ A*e s := by
    let M : ℝ := C*B^s*(s.factorial:ℝ)
    let N : ℕ := K-s+1
    have hsK : s ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hc (n : ℕ) : ‖WP.coeff (f s) n‖ ≤ M/R^n :=
      coeff_norm_le_circle_bound (f s) R M hR (hf s) (hbound s) n
    have ht := gaussian_polynomial_norm_outer_tail (WP.coeff (f s)) M R τ h hM hR hτ hh hc N
    change Real.sqrt h*I s ≤ M*D^(2*N)*Real.exp (-h*τ^2/4)*Real.sqrt (8*Real.pi)*
      (1+(N.factorial:ℝ)*(8/h)^N) at ht
    have hNK : N ≤ K+1 := by dsimp [N]; omega
    have hfac := gaussian_moment_tail_factor_le_one h hh N K hNK hsmall
    have hpow : D^(2*N) ≤ D^(2*(K+1)) := pow_le_pow_right₀ hD (by omega)
    have ht' : Real.sqrt h*I s ≤ 2*M*D^(2*(K+1))*Real.exp (-h*τ^2/4)*Real.sqrt (8*Real.pi) := by
      apply ht.trans
      calc _ ≤ M*D^(2*(K+1))*Real.exp (-h*τ^2/4)*Real.sqrt (8*Real.pi)*2 := by
               gcongr
               linarith only [hfac]
           _ = _ := by ring
    calc _ = (Real.sqrt h*I s)/h^s := by rw [div_eq_mul_inv,inv_pow]; ring
         _ ≤ (2*M*D^(2*(K+1))*Real.exp (-h*τ^2/4)*Real.sqrt (8*Real.pi))/h^s :=
           div_le_div_of_nonneg_right ht' (pow_nonneg hh.le s)
         _ = _ := by dsimp [M,A,e]; ring
  have htotal : Real.sqrt h*(∑ s ∈ Finset.range (K+1),h⁻¹^s*I s) ≤ A*2 := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ s ∈ Finset.range (K+1),A*e s := Finset.sum_le_sum hterm
         _ = A*(∑ s ∈ Finset.range (K+1),e s) := (Finset.mul_sum _ _ _).symm
         _ ≤ A*2 := mul_le_mul_of_nonneg_left (gaussian_gevrey_one_prefix_bound B h hB hh K hwindow) hA
  have hsum : 0 ≤ ∑ s ∈ Finset.range (K+1),h⁻¹^s*I s :=
    Finset.sum_nonneg (fun s _hs => mul_nonneg (pow_nonneg (inv_nonneg.mpr hh.le) s) (hIn s))
  have hfac : Real.sqrt h/(2*Real.pi) ≤ Real.sqrt h :=
    div_le_self (Real.sqrt_nonneg h) (by linarith only [Real.pi_gt_three])
  exact ((mul_le_mul_of_nonneg_right hfac hsum).trans htotal).trans_eq (by dsimp [A,D]; ring)

end WP.HigherOrder.V5
