import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyRerootSaturation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteDilation
import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticObjects

/-! Match the exact limiting vertical scales of the ordinary finite
height and label paths to the original deterministic cWP factor. -/

noncomputable section
set_option autoImplicit false
open scoped unitInterval ENNReal

namespace WP.V5.Brownian.BC

open WP.V5.Brownian WP.V5.Brownian.TangentCoding

/-- Multiplying the lifetime by a positive constant keeps the exact
identifications. Multiplying the labels by a positive constant
multiplies the resulting quotient distance on this same code. -/
theorem originalOrdinaryChainKernel_vertical_scales
    (e z : C(ℝ,ℝ)) (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (s t : I) :
    originalOrdinaryChainKernel (h • e) (a • z) (s,t) =
      (a/2)*(chainEDistance (finiteTreeSame 1 e) (finiteCost 1 z) s t).toReal := by
  have hTime (s : I) : scaleFiniteTime 1 zero_lt_one s = s := by
    apply Subtype.ext
    exact mul_one (s:ℝ)
  have he : dilatedPath 1 h e = ⇑(h • e) := by
    funext x
    simp [dilatedPath,ContinuousMap.coe_smul,smul_eq_mul]
  have hz : dilatedPath 1 a z = ⇑(a • z) := by
    funext x
    simp [dilatedPath,ContinuousMap.coe_smul,smul_eq_mul]
  have hd := finiteCodeProjection_dist_dilation 1 a h zero_lt_one ha hh e z e.continuous z.continuous s t
  change (chainEDistance (finiteTreeSame 1 (dilatedPath 1 h e)) (finiteCost 1 (dilatedPath 1 a z))
    (scaleFiniteTime 1 zero_lt_one s) (scaleFiniteTime 1 zero_lt_one t)).toReal =
    a*(chainEDistance (finiteTreeSame 1 e) (finiteCost 1 z) s t).toReal at hd
  rw [hTime,hTime,he,hz] at hd
  rw [originalOrdinaryChainKernel_apply,hd]
  ring

/-- The ordinary unscaled Brownian code paired with the exact label
multiplier (2c_{mathrm{WP}}) yields the original Y.13 kernel. -/
theorem originalOrdinaryChainKernel_at_original_cWP
    (e z : C(ℝ,ℝ)) (h : ℝ) (hh : 0 < h) (s t : I) :
    originalOrdinaryChainKernel (h • e) ((2*cWP) • z) (s,t) =
      cWP*(chainEDistance (finiteTreeSame 1 e) (finiteCost 1 z) s t).toReal := by
  have hc : 0 < cWP := by
    unfold cWP
    exact div_pos (mul_pos (by norm_num) Real.pi_pos)
      (Real.sqrt_pos.2 (mul_pos (by norm_num) WP.firstJ0Zero_pos))
  rw [originalOrdinaryChainKernel_vertical_scales e z h (2*cWP) hh
    (mul_pos (by norm_num) hc)]
  ring

end WP.V5.Brownian.BC
