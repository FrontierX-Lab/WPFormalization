import Papers.WP.Proof.HigherOrder.V5GaussianRawTaylorRemainder

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- The scalar integral of the polynomial NORM, on the actual closed
Gaussian tail. It is stronger than a norm of the vector-valued integral. -/
lemma gaussian_polynomial_norm_outer_tail (c : ℕ → ℂ) (M R τ h : ℝ)
    (hM : 0 ≤ M) (hR : 0 < R) (hτ : 0 < τ) (hh : 0 < h)
    (hc : ∀ n, ‖c n‖ ≤ M/R^n) (N : ℕ) :
    Real.sqrt h*(∫ w : ℝ in {w : ℝ | τ ≤ |w|},Real.exp (-h*w^2/2)*
      ‖∑ n ∈ Finset.range (2*N),c n*(w:ℂ)^n‖) ≤
      M*(2*max 1 R⁻¹)^(2*N)*Real.exp (-h*τ^2/4)*Real.sqrt (8*Real.pi)*
        (1+(N.factorial:ℝ)*(8/h)^N) := by
  let A : ℝ := M*(2*max 1 R⁻¹)^(2*N)*Real.exp (-h*τ^2/4)
  let g : ℝ → ℝ := fun w => A*((1+w^(2*N))*Real.exp (-(h/4)*w^2))
  let E : Set ℝ := {w : ℝ | τ ≤ |w|}
  have hE : MeasurableSet E := (isClosed_le continuous_const continuous_abs).measurableSet
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hgi : Integrable (fun w : ℝ => (1+w^(2*N))*Real.exp (-(h/4)*w^2)) := by
    convert! (integrable_exp_neg_mul_sq (show 0 < h/4 by linarith only [hh])).add
      (gaussian_even_power_integrable (h/4) (by linarith only [hh]) N) using 1
    funext w
    simp only [Pi.add_apply]
    ring
  have hg : Integrable g := hgi.const_mul A
  have hgn (w : ℝ) : 0 ≤ g w := by dsimp [g]; rw [pow_mul]; positivity
  have hpoint (w : ℝ) (hw : w ∈ E) :
      Real.exp (-h*w^2/2)*‖∑ n ∈ Finset.range (2*N),c n*(w:ℂ)^n‖ ≤ g w := by
    have hsq : τ^2 ≤ w^2 := by
      have hτw : τ ≤ |w| := hw
      nlinarith only [sq_abs w,mul_self_le_mul_self hτ.le hτw]
    have hexp : Real.exp (-h*w^2/2) ≤ Real.exp (-h*τ^2/4)*Real.exp (-(h/4)*w^2) := by
      rw [←Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hsq hh.le])
    calc _ ≤ (Real.exp (-h*τ^2/4)*Real.exp (-(h/4)*w^2))*
            (M*(2*max 1 R⁻¹)^(2*N)*(1+w^(2*N))) :=
              mul_le_mul hexp (gaussian_finite_polynomial_norm_bound c M R hM hR hc N w)
                (norm_nonneg _) (by positivity)
         _ = g w := by dsimp [g,A]; ring
  have hb := integral_mono_of_nonneg
    (ae_of_all (volume.restrict E) (fun w => show 0 ≤ Real.exp (-h*w^2/2)*
      ‖∑ n ∈ Finset.range (2*N),c n*(w:ℂ)^n‖ by positivity)) hg.integrableOn
    (ae_restrict_of_forall_mem hE hpoint)
  have hs : (∫ w : ℝ in E,g w) ≤ ∫ w : ℝ,g w :=
    setIntegral_le_integral hg (ae_of_all _ hgn)
  have hG : (∫ w : ℝ,(1+w^(2*N))*Real.exp (-(h/4)*w^2)) ≤
      (1+(N.factorial:ℝ)*(8/h)^N)*Real.sqrt (8*Real.pi/h) := by
    simp only [add_mul,one_mul]
    rw [integral_add (integrable_exp_neg_mul_sq (show 0 < h/4 by linarith only [hh]))
      (gaussian_even_power_integrable (h/4) (by linarith only [hh]) N)]
    have h0 := gaussian_even_moment_factorial_bound (h/4) (by linarith only [hh]) 0
    simp only [Nat.mul_zero,pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one] at h0
    have hN := gaussian_even_moment_factorial_bound (h/4) (by linarith only [hh]) N
    rw [show 2/(h/4)=8/h by ring,show 2*Real.pi/(h/4)=8*Real.pi/h by ring] at hN
    rw [show 2*Real.pi/(h/4)=8*Real.pi/h by ring] at h0
    exact (add_le_add h0 hN).trans_eq (by ring)
  have hroot : Real.sqrt h*Real.sqrt (8*Real.pi/h)=Real.sqrt (8*Real.pi) := by
    rw [←Real.sqrt_mul hh.le]
    congr 1
    field_simp
  calc _ ≤ Real.sqrt h*(∫ w : ℝ,g w) := mul_le_mul_of_nonneg_left (hb.trans hs) (Real.sqrt_nonneg h)
       _ = A*(Real.sqrt h*(∫ w : ℝ,(1+w^(2*N))*Real.exp (-(h/4)*w^2))) := by
         rw [integral_const_mul]
         ring
       _ ≤ A*(Real.sqrt h*((1+(N.factorial:ℝ)*(8/h)^N)*Real.sqrt (8*Real.pi/h))) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG (Real.sqrt_nonneg h)) hA
       _ = _ := by rw [mul_left_comm (Real.sqrt h),hroot]; dsimp [A]; ring

end WP.HigherOrder.V5
