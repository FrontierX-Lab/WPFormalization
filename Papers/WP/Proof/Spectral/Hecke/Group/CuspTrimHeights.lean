import Papers.WP.Proof.Spectral.CriticalMatching.FunnelSmoothFamily.LiteralCuspChoice
import Papers.WP.Proof.Spectral.Funnel.PingPong.ParabolicComplexAction

/-! The actual two normalized depth-four cusp cells, upstairs and in the
same original two-parabolic quotient. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.HeckeIndexTwoProof

open Set UpperHalfPlane
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FunnelSmoothFamily
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.ParabolicPairProof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open scoped MatrixGroups UpperHalfPlane

/-- The actual image of a full period in a depth-four cusp frame. -/
def projectedDepthFourCusp (w : ℝ) (P : SL(2,ℝ)) :
    Set (OrbitSurface (twoParabolicSLGroup w)) :=
  OrbitSurface.projection (twoParabolicSLGroup w) '' ((fun z : ℍ => P • z) '' horoballStrip 1 4)

private theorem first_frame_re_im (w : ℝ) (hw : 0<w) (u : ℍ) :
    (firstCuspFrame w • u).re=w*u.re ∧ (firstCuspFrame w • u).im=w*u.im := by
  have h := firstCuspFrame_action w hw u
  constructor
  · have hre := congrArg Complex.re h
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      coe_re] using hre
  · have him := congrArg Complex.im h
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      coe_im] using him

private theorem first_trim_period_representative (w : ℝ) (hw : 0<w) (z : ℍ) (hz : 4*w<z.im) :
    ∃ (m : ℤ) (u : ℍ), u∈horoballStrip 1 4 ∧
      (parabolicA w)^m • z=firstCuspFrame w • u := by
  let P := firstCuspFrame w
  let u₀ := P⁻¹ • z
  have heq : P • u₀=z := smul_inv_smul P z
  have h₀ := first_frame_re_im w hw u₀
  change (P • u₀).re=_ ∧ (P • u₀).im=_ at h₀
  rw [heq] at h₀
  let m : ℤ := -⌊u₀.re⌋
  let z₁ := (parabolicA w)^m • z
  let u := P⁻¹ • z₁
  have he : P • u=z₁ := smul_inv_smul P z₁
  have h₁ := first_frame_re_im w hw u
  change (P • u).re=_ ∧ (P • u).im=_ at h₁
  rw [he] at h₁
  have hT := parabolicA_zpow_coe_smul w m z
  change (z₁:ℂ)=(z:ℂ)+((m:ℝ)*w:ℝ) at hT
  have hTr : z₁.re=z.re+(m:ℝ)*w := by
    simpa only [Complex.add_re,Complex.ofReal_re,coe_re] using congrArg Complex.re hT
  have hTi : z₁.im=z.im := by
    simpa only [Complex.add_im,Complex.ofReal_im,coe_im,add_zero] using congrArg Complex.im hT
  have hu : u.re=Int.fract u₀.re := by
    have hE : w*u.re=w*(u₀.re+(m:ℝ)) := by
      rw [←h₁.1,hTr,h₀.1]
      ring
    rw [mul_left_cancel₀ hw.ne' hE]
    change u₀.re+((-⌊u₀.re⌋ : ℤ):ℝ)=u₀.re-(⌊u₀.re⌋:ℤ)
    rw [Int.cast_neg,sub_eq_add_neg]
  have hY : 4<u.im := by
    have hY' : w*4<w*u.im := by rwa [←h₁.2,hTi,mul_comm w 4]
    exact lt_of_mul_lt_mul_left hY' hw.le
  exact ⟨m,u,⟨⟨(Int.fract_nonneg _).trans_eq hu.symm,hu.trans_lt (Int.fract_lt_one _)⟩,hY⟩,he.symm⟩

/-- Points above raw height four times the original translation period project
into the first literal depth-four cusp cell. -/
theorem projection_mem_first_depth_four_cusp (w : ℝ) (hw : 0<w) (z : ℍ) (hz : 4*w<z.im) :
    OrbitSurface.projection (twoParabolicSLGroup w) z∈projectedDepthFourCusp w (firstCuspFrame w) := by
  obtain ⟨m,u,hu,he⟩ := first_trim_period_representative w hw z hz
  refine ⟨firstCuspFrame w • u,mem_image_of_mem _ hu,?_⟩
  rw [←he]
  exact OrbitSurface.projection_smul _ ((originalAElement w)^m) z

/-- In the second copy the same height cap cuts out the other literal periodic
cusp, with the actual B deck translation. -/
theorem projection_mem_second_depth_four_cusp (w : ℝ) (hw : 0<w) (z : ℍ) (hz : 4*w<z.im) :
    OrbitSurface.projection (twoParabolicSLGroup w) (heckeInversion • z)∈
      projectedDepthFourCusp w (secondCuspFrame w) := by
  obtain ⟨m,u,hu,he⟩ := first_trim_period_representative w hw z hz
  let b : twoParabolicSLGroup w := ⟨parabolicB w,Subgroup.subset_closure (Or.inr rfl)⟩
  have hb : heckeInversion*(parabolicA w)^m*heckeInversion⁻¹=(parabolicB w)^m := by
    change (MulAut.conj heckeInversion) ((parabolicA w)^m)=(parabolicB w)^m
    rw [map_zpow]
    congr 1
    exact inversion_conjugate_A w
  have hC : (b^m:twoParabolicSLGroup w) • (heckeInversion • z)=secondCuspFrame w • u := by
    change (parabolicB w)^m • (heckeInversion • z)=(heckeInversion*firstCuspFrame w) • u
    rw [←hb, mul_smul,mul_smul,inv_smul_smul,he,mul_smul]
  refine ⟨secondCuspFrame w • u,mem_image_of_mem _ hu,?_⟩
  rw [←hC]
  exact OrbitSurface.projection_smul _ (b^m) _

end WP.V5.Spectral.HeckeIndexTwoProof
