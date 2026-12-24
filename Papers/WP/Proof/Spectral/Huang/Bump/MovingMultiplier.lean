import Papers.WP.Proof.Spectral.HuangMultiplierDefinitions
import Papers.WP.Proof.Spectral.Huang.Bump.HuangBumpTests

/-! The original fixed bump multiplier shared by the leading measure and moving tests. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.ActualMeanCorrection
open CriticalCountProof WP.V5.Task2.CriticalMoving

/-- The ordinary fixed bump of the actual trace supplies the already
formalized scalar multiplier in the moving test definitions. -/
def traceMovingMultiplier (b : HuangBump) : HuangMultiplier := by
  let L := (actual_bump_tests b).choose
  have h := (actual_bump_tests b).choose_spec.choose_spec
  have h₁ := h.2.2.2 1 le_rfl
  have hs (x : ℝ) (hx : L < |x|) : huangBumpConvolution b x = 0 := by
    have ht := h₁.2.2.2.2.2 x
    simpa [huangConvolutionTest,huangPositiveConvolutionPower_zero] using ht (by simpa [L] using hx)
  refine { b₀ := b.toFun
           smooth := b.smooth
           compactSupport := b.compact_support
           even := b.even
           nonneg := b.nonneg
           L := L
           L_pos := zero_lt_one.trans_le h.1
           support_h := ?_
           integral_h := bump_convolution_integral_one b }
  intro x hx
  change huangBumpConvolution b x ≠ 0 at hx
  have hAbs : |x| ≤ L := le_of_not_gt (fun ht => hx (hs x ht))
  exact abs_le.mp hAbs

theorem trace_moving_multiplier_endpoint (b : HuangBump) :
    (traceMovingMultiplier b).endpoint = huangMultiplierA b := by
  unfold HuangMultiplier.endpoint HuangMultiplier.imaginaryValue huangMultiplierA
  congr 1
  funext u
  change huangBumpConvolution b u * Real.cosh (1/2*u) = huangBumpConvolution b u * Real.cosh (u/2)
  rw [show (1:ℝ)/2*u=u/2 by ring]

end WP.V5.Spectral.ActualMeanCorrection
