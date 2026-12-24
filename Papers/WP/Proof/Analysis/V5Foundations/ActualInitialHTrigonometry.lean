import Papers.WP.Proof.Statements.Kernels
import Papers.WP.Proof.Analysis.BesselZeros
/-! The literal initial H trigonometric identity, proved from actual K/H
and sinc identities, without any square-root branch restriction. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsInitialHProof
open WP.Analysis

lemma initial_h_weighted_sine (w : ℂ) :
    w^3*H 0 (w^2/2)=3*(Complex.sin w-w*Complex.cos w) := by
  let F : ℂ → ℂ := fun w => w^3*H 0 (w^2/2)-3*(Complex.sin w-w*Complex.cos w)
  have hd (w : ℂ) : HasDerivAt F 0 w := by
    have hcomp := ((H_differentiable 0 (w^2/2)).hasDerivAt).comp w
      (((hasDerivAt_id w).pow 2).div_const 2)
    have ha := ((hasDerivAt_id w).pow 3).mul hcomp
    have hb := ((Complex.hasDerivAt_sin w).sub
      ((hasDerivAt_id w).mul (Complex.hasDerivAt_cos w))).const_mul 3
    convert ha.sub hb using 1
    · rfl
    · dsimp only [id_eq,Function.comp_def,Pi.pow_apply]
      have he := kernel_differential 0 (w^2/2)
      have hs : w*K 0 (w^2/2)=Complex.sin w := by
        simpa only [K,rootKernel] using rootKernel_sine w
      linear_combination 3*w^2*he-3*w*hs
  have hc := is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt)
    (fun w => (hd w).deriv) w 0
  have hzero : F 0=0 := by simp [F]
  rw [hzero] at hc
  exact sub_eq_zero.mp hc


lemma initial_h_trigonometric_formula (z : ℂ) (hz : z≠0) :
    H 0 z=3*(Complex.sin (Complex.sqrt (2*z))-
      Complex.sqrt (2*z)*Complex.cos (Complex.sqrt (2*z)))/(Complex.sqrt (2*z))^3 := by
  let w := Complex.sqrt (2*z)
  have hw : w^2=2*z := complex_sqrt_sq _
  have hw0 : w≠0 := by
    intro he
    rw [he,zero_pow (by norm_num : (2:ℕ)≠0)] at hw
    exact (mul_ne_zero (by norm_num : (2:ℂ)≠0) hz) hw.symm
  have hs : w^2/2=z := by rw [hw];ring
  have he := initial_h_weighted_sine w
  rw [hs] at he
  apply (eq_div_iff (pow_ne_zero 3 hw0)).mpr
  linear_combination he

end WP.V5.FoundationsInitialHProof
