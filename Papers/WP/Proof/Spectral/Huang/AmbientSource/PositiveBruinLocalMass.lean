import Papers.WP.Proof.Spectral.Huang.AmbientSource.NativePretrace
import Papers.WP.Proof.Spectral.Huang.AmbientSource.CompactTruncation
import Papers.WP.Proof.Spectral.Huang.AmbientSource.UniformAbelKernel
import Papers.WP.Proof.Spectral.Funnel.ShiftedFourier.ActualTests

/-! The original positive base test bounds its local spectral mass on its
actual compact cutoff, without a separate spectral counting asymptotic. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.HuangContinuous
open WP.V5.Spectral.ActualMeanCorrection WP.V5.Spectral.MultiplierProperties
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicModel
open Set MeasureTheory Polynomial
open scoped UpperHalfPlane MatrixGroups

private theorem huangPolynomialTest_X_eq_bump (b : HuangBump) :
    huangPolynomialTest b (Polynomial.X*1) = huangBumpConvolution b := by
  funext u
  simp [huangPolynomialTest,huangConvolutionTest,huangPositiveConvolutionPower_zero]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "S" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "Lift" => sourceLift W g n hs X
local notation "Γ" => SL2Lift.group (sourceLift W g n hs X)
local notation "Coord" => sourceIsometry S (hc g n X) Lift

/-- The actual positive periodized bump has one bound throughout the
physical compact truncation, at every covering lift of that set. -/
theorem source_positive_bruin_diagonal_bound (b : HuangBump) (Y : ℝ) (hY : 1 ≤ Y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℍ, (S).project z ∈ truncation A B W g n hs X Y →
      ‖periodizedAbelKernel Γ (huangPolynomialTest b (Polynomial.X*1)) z z‖ ≤ M := by
  let : DiscreteTopology Γ := source_lift_discrete S Lift
  let K := (Coord).symm '' truncation A B W g n hs X Y
  have hK : IsCompact K := (actual_truncation_compact A B W g n hs X Y hY).image (Coord).symm.continuous
  let m := traceMovingMultiplier b
  let f := huangBumpConvolution b
  have hf : ∀ t > m.L, f t = 0 := by
    intro t ht
    by_contra h
    have hx : t ∈ Function.support m.h := h
    exact ht.not_ge (m.support_h hx).2
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    have h := (WP.V5.Spectral.ShiftedFourier.actual_convolution_test_smooth_compact b 1 le_rfl).2
    simpa only [huangConvolutionTest, Nat.one_ne_zero, ite_false, Nat.sub_self,
      huangPositiveConvolutionPower_zero,f] using h
  obtain ⟨M,hM,hB⟩ := periodizedAbelKernel_diagonal_bound Γ K hK f hsmooth
    (CriticalCountProof.bump_convolution_even b) m.L m.L_pos.le hf
  refine ⟨M,hM,?_⟩
  intro z hz
  rw [huangPolynomialTest_X_eq_bump]
  exact hB z ⟨(S).project z,hz,by
    rw [← sourceIsometry_projection S (hc g n X) Lift z,(Coord).symm_apply_apply]⟩

end WP.V5.AmbientSpectral
