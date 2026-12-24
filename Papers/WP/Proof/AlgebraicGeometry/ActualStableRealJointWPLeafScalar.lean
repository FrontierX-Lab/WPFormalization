import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFourth

/-! Differentiate the motion in the normalized chart and compute the metric ratio. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
    {F G : StableMarkedCurveFamily K₀ g (n + 1)}
    [Smooth F.prestable.projection] [Smooth G.prestable.projection]

namespace Surface


open IsManifold
namespace Sphere

local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "C₅" => StableMarkedCurveFamily K₀ 0 5
local notation "C₄" => StableMarkedCurveFamily K₀ 0 4
local notation "R₀" x:max => retainedCurve h₄ x
open Physical Pieces
open scoped Real
theorem moving_deriv {u l : ℂ → ℂ} {x d : ℂ} (hu : AnalyticAt ℂ u x)
    (hl : AnalyticAt ℂ l 0) (hx : l 0 = x)
    (he : ∀ᶠ s in 𝓝 0, u (l s) - u x = d * s * (u (l s) - 1)) :
    deriv u x * deriv l 0 = d * (u x - 1) := by
  have hu' : AnalyticAt ℂ u (l 0) := hx.symm ▸ hu
  have ha := hu'.differentiableAt.hasDerivAt.comp 0 hl.differentiableAt.hasDerivAt
  have hb := ((hasDerivAt_id' (0 : ℂ)).const_mul d).mul (ha.sub_const 1)
  have hh := (ha.sub_const (u x)).unique (hb.congr_of_eventuallyEq he)
  simpa only [Function.comp_apply, hx, mul_one, mul_zero, zero_mul, add_zero] using hh

theorem moving_scalar {u' l' s e' d' t' f u : ℂ} (he : u' * l' = s * (u - 1))
    (hh : d' * l' = e' * t') (hf : t' * f = 1) (hs : s ≠ 0) (hu : u ≠ 1)
    (hd : d' ≠ 0) (he' : e' ≠ 0) {a b : ℝ}
    (ha : Real.exp a = Real.exp b * Complex.normSq e') :
    Complex.normSq f / (2 * Real.exp a) = Complex.normSq (u' / (s * (u - 1))) /
      (2 * Real.exp (b + Real.log (Complex.normSq d'))) := by
  have hn := mul_ne_zero hs (sub_ne_zero.mpr hu)
  have h₁ : l' * (f / e' * d') = 1 := by
    rw [show l' * (f / e' * d') = (d' * l') * f / e' by ring, hh, mul_assoc, hf,
      mul_one, div_self he']
  have h₂ : u' / (s * (u - 1)) = f / e' * d' := by
    apply (div_eq_iff hn).mpr
    rw [← he, mul_comm (f / e' * d'), mul_assoc, h₁, mul_one]
  rw [h₂, Complex.normSq_mul, map_div₀, ha, Real.exp_add, Real.exp_log
    (Complex.normSq_pos.mpr hd)]
  have hm := (Complex.normSq_pos.mpr he').ne'
  have hd' := (Complex.normSq_pos.mpr hd).ne'
  field_simp

end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
