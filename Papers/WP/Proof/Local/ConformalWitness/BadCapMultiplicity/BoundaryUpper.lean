import Papers.WP.Proof.Analysis.BoundaryFactorBasic
import Papers.WP.Proof.Analysis.BoundaryFactorMomentCore
import Papers.WP.Proof.Coefficients.V5CoefficientsVolumeContinuation.ProfileBox
import Papers.WP.Proof.Local.V5Parameters

/-! The exact exponential boundary-profile upper bound in Appendix X.2. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped Topology

namespace WP.V5.Local.ConformalWitness.BadCapMultiplicity

open WP.Analysis WP.V5.CoefficientsVolume.Continuation

private theorem real_besselI₀_le_exp (x : ℝ) (hx : 0≤x) : (I₀ (x:ℂ)).re≤Real.exp x := by
  let a (j : ℕ) := (x/2)^j/(j.factorial:ℝ)
  have ha : HasSum a (Real.exp (x/2)) := boundary_exp_hasSum (x/2)
  have hNonneg (j : ℕ) : 0≤a j := by dsimp [a]; positivity
  have hBound (j : ℕ) : (a j)^2≤Real.exp (x/2)*a j := by
    have hn := ha.summable.le_tsum j (fun i _=>hNonneg i)
    rw [ha.tsum_eq] at hn
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hn (hNonneg j)
  have hs := Summable.of_nonneg_of_le (fun j=>sq_nonneg (a j)) hBound
    (ha.summable.mul_left (Real.exp (x/2)))
  have hI : I₀ (x:ℂ) = ((∑' j,(a j)^2 : ℝ):ℂ) := by
    unfold I₀
    have hC := hs.hasSum.mapL Complex.ofRealCLM
    change _ = Complex.ofRealCLM (∑' j, (a j)^2)
    rw [←hC.tsum_eq]
    apply tsum_congr
    intro j
    simp only [a,Complex.ofRealCLM_apply,Complex.ofReal_pow,Complex.ofReal_div,
      Complex.ofReal_ofNat,Complex.ofReal_natCast,div_pow,←pow_mul]
    rw [Nat.mul_comm 2 j]
  rw [hI,Complex.ofReal_re]
  calc
    _ ≤ ∑' j,Real.exp (x/2)*a j := hs.tsum_le_tsum hBound (ha.summable.mul_left _)
    _ = Real.exp x := by rw [tsum_mul_left,ha.tsum_eq,←Real.exp_add]; congr 1; ring

/-- Both the nonnegativity and sharp `e^(L/2)` upper bound hold for the
paper's actual scalar boundary factor, for every allowed saddle. -/
theorem actual_boundary_factor_upper (Y L : ℝ) (hY : Y∈Icc (0:ℝ) y₀) (hL : 0≤L) :
    0≤boundaryFactor Y L ∧ boundaryFactor Y L≤Real.exp (L/2) := by
  refine ⟨(boundaryFactor_pos Y L).le,?_⟩
  unfold boundaryFactor
  have h := intervalIntegral.integral_mono_on (μ:=volume) (show (0:ℝ)≤1 by norm_num)
    ((boundary_integrand_continuous Y L).intervalIntegrable _ _) (intervalIntegrable_const (c:=Real.exp (L/2)))
    (fun s hs=>?_)
  · simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul,Complex.ofReal_mul,Complex.ofReal_div] using h
  · have harg := boundary_kernel_argument 1 1 Y s (by norm_num) le_rfl hY hs
    have harg₁ : T Y-Delta Y*s^2≤Real.pi^2/4 := by simpa only [one_mul] using harg.2
    have hS : Real.sqrt (T Y-Delta Y*s^2) ≤ Real.pi/2 := by
      apply (Real.sqrt_le_iff).2
      exact ⟨by positivity,by nlinarith⟩
    have hu : L/Real.pi*Real.sqrt (T Y-Delta Y*s^2)≤L/2 := by
      apply (le_trans (mul_le_mul_of_nonneg_left hS (div_nonneg hL Real.pi_pos.le)))
      field_simp [Real.pi_ne_zero]
      exact le_rfl
    exact (real_besselI₀_le_exp _ (by positivity)).trans (Real.exp_le_exp.mpr hu)

end WP.V5.Local.ConformalWitness.BadCapMultiplicity
