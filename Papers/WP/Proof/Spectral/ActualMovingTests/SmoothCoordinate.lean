import Papers.WP.Proof.Spectral.ActualMovingTests.Coordinate
import Mathlib
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ActualMovingTests
open Set Filter MeasureTheory
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.MultiplierExistence
  WP.V5.Spectral.MultiplierProperties
open scoped Topology

/-- The SAME original Fourier integral is entire. A local complex
parameter domination is proved, not postulated as a new analytic input. -/
lemma multiplier_f_differentiable (b : HuangMultiplier) : Differentiable ℂ b.f := by
  intro z
  let F : ℂ → ℝ → ℂ := fun r u => (b.h u:ℂ)*Complex.exp (-Complex.I*r*(u:ℂ))
  let F' : ℂ → ℝ → ℂ := fun r u =>
    (b.h u:ℂ)*Complex.exp (-Complex.I*r*(u:ℂ))*(-Complex.I*(u:ℂ))
  let R : ℝ := |z.im|+1
  let B : ℝ → ℝ := fun u => b.h u*(Real.exp (R*|u|)*|u|)
  have hR : 0<R := by dsimp [R];positivity
  have hhC : Continuous (fun u : ℝ => (b.h u:ℂ)) := Complex.continuous_ofReal.comp (continuous_h b)
  have hcC : HasCompactSupport (fun u : ℝ => (b.h u:ℂ)) :=
    (multiplier_h_compact b).comp_left (g := Complex.ofReal) rfl
  have hInt (r : ℂ) : Integrable (F r) := by
    have hg : Continuous (fun u : ℝ => Complex.exp (-Complex.I*r*(u:ℂ))) := by fun_prop
    exact (hhC.mul hg).integrable_of_hasCompactSupport hcC.mul_right
  have hB : Integrable B := integrable_h_mul b _ (by fun_prop)
  have hD : Integrable (F' z) ∧ HasDerivAt (fun r => ∫ u, F r u) (∫ u, F' z u) z := by
    apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Metric.ball z 1) (bound := B) (Metric.ball_mem_nhds z zero_lt_one)
    · exact Eventually.of_forall fun r => (hInt r).aestronglyMeasurable
    · exact hInt z
    · have hd : Continuous (F' z) := by dsimp [F'];fun_prop
      exact hd.aestronglyMeasurable
    · apply Eventually.of_forall
      intro u r hr
      have hr' : ‖r-z‖<1 := by simpa only [Metric.mem_ball,dist_eq_norm] using hr
      have hIm : |r.im-z.im|<1 := by
        have hh := (Complex.abs_im_le_norm (r-z)).trans_lt hr'
        simpa only [Complex.sub_im] using hh
      have hab : |r.im|≤R := by
        dsimp [R]
        have hh : |r.im|≤|r.im-z.im|+|z.im| := by
          simpa only [sub_add_cancel] using abs_add_le (r.im-z.im) z.im
        linarith
      have he : r.im*u≤R*|u| := (le_abs_self (r.im*u)).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hab (abs_nonneg u))
      have hn : ‖F' r u‖=b.h u*Real.exp (r.im*u)*|u| := by
        dsimp [F']
        rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (multiplier_h_nonneg b u),Complex.norm_exp]
        simp only [norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
        congr 2
        simp [Complex.mul_re,Complex.mul_im]
      rw [hn]
      dsimp [B]
      have hh := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (multiplier_h_nonneg b u)
      have hh' := mul_le_mul_of_nonneg_right hh (abs_nonneg u)
      nlinarith
    · exact hB
    · apply Eventually.of_forall
      intro u r hr
      have he := (Complex.hasDerivAt_exp (-Complex.I*r*(u:ℂ))).comp r
        (((hasDerivAt_id r).const_mul (-Complex.I)).mul_const (u:ℂ))
      have hh := he.const_mul (b.h u:ℂ)
      dsimp [F,F']
      convert hh using 1 <;> first | rfl | (simp only [mul_one];ring)
  change DifferentiableAt ℂ (fun r => ∫ u, F r u) z
  exact hD.2.differentiableAt

/-- Full real C-infinity of the SAME imaginary-value function, obtained
from actual entire f and the proved original imaginary-axis identity. -/
lemma imaginaryValue_contDiff (b : HuangMultiplier) : ContDiff ℝ (⊤:ℕ∞) b.imaginaryValue := by
  have hf : ContDiff ℂ (⊤:ℕ∞) b.f := (multiplier_f_differentiable b).contDiff
  have hr : ContDiff ℝ (⊤:ℕ∞) b.f := hf.restrict_scalars ℝ
  have ha : ContDiff ℝ (⊤:ℕ∞) (fun τ : ℝ => Complex.I*(τ:ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hh := Complex.reCLM.contDiff.comp (hr.comp ha)
  convert hh using 1
  funext τ
  change b.imaginaryValue τ = (b.f (Complex.I*(τ:ℂ))).re
  rw [imaginary_axis b τ]
  rfl

/-- The literal sqrt coordinate is smooth ONLY on the open positive axis. -/
lemma coordinate_contDiffOn_pos (b : HuangMultiplier) :
    ContDiffOn ℝ (⊤:ℕ∞) (coordinate b) (Ioi 0) := by
  intro t ht
  change ContDiffWithinAt ℝ (⊤:ℕ∞) (fun t => b.imaginaryValue (Real.sqrt t)) (Ioi 0) t
  exact ((imaginaryValue_contDiff b).contDiffAt.comp t (Real.contDiffAt_sqrt ht.ne')).contDiffWithinAt

#print axioms multiplier_f_differentiable
#print axioms imaginaryValue_contDiff
#print axioms coordinate_contDiffOn_pos
end WP.V5.Spectral.ActualMovingTests
