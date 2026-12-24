import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFamilyRatio
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFibreMetric

/-! Affine rigidity in the coordinate where the old first two marks are one and infinity. -/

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

theorem affine_line (f g : ℂ → ℂ)
    (hf : Differentiable ℂ f) (hg : DifferentiableAt ℂ g 0) (hn : deriv g 0 ≠ 0)
    (h₁ : f 1 = 1) (hg₀ : g 0 = 0)
    (hc : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z = (f z⁻¹)⁻¹) (z : ℂ) :
    f z - 1 = (1 - f 0) * (z - 1) := by
  have hd : Differentiable ℂ (dslope f 0) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (c := 0) univ_mem).mpr hf.differentiableOn)
  have hl : Tendsto (dslope f 0) (cocompact ℂ) (𝓝 ((deriv g 0)⁻¹ - 0)) := by
    rw [← Metric.cobounded_eq_cocompact]
    have ht : Tendsto (fun x : ℂ => x⁻¹) (Bornology.cobounded ℂ) (𝓝[≠] 0) :=
      tendsto_inv₀_cobounded'
    have h := hg.hasDerivAt.tendsto_slope
    have h' := (h.inv₀ hn).comp ht
    have h₀ : Tendsto (fun x : ℂ => f 0 * x⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
      simpa using tendsto_inv₀_cobounded.const_mul (f 0)
    apply (h'.sub h₀).congr'
    filter_upwards [ht.eventually self_mem_nhdsWithin, ht.eventually hc] with x hx hx'
    have hy : x ≠ 0 := fun h => hx (by rw [h, inv_zero]; exact rfl)
    rw [Function.comp_apply, dslope_of_ne f hy, slope_def_field, slope_def_field,
      hg₀, hx', inv_inv, sub_zero, sub_zero, sub_zero, div_eq_mul_inv, div_eq_mul_inv, inv_inv]
    simp only [mul_inv_rev, inv_inv]
    ring
  have h : dslope f 0 z = dslope f 0 1 :=
    (hd.apply_eq_of_tendsto_cocompact z hl).trans (hd.apply_eq_of_tendsto_cocompact 1 hl).symm
  have hh := sub_smul_dslope f 0 z
  rw [h, dslope_of_ne f one_ne_zero, slope_def_field, h₁, sub_zero, sub_zero, div_one,
    smul_eq_mul] at hh
  linear_combination -hh

end Sphere
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
