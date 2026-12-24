import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-! Rigidity in two reciprocal coordinates by Liouville's theorem. -/

noncomputable section
set_option autoImplicit false
open Filter Metric
open scoped Topology
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface

theorem reciprocal_rigidity (f g k : ℂ → ℂ)
    (hf : Differentiable ℂ f) (hg : ContinuousAt g 0) (hk : DifferentiableAt ℂ k 0)
    (h₀ : f 0 = 0) (h₁ : f 1 = 1) (hg₀ : g 0 = 0) (hk₀ : k 0 = 0)
    (hi : ∀ z, k (g z) = z) (hc : ∀ z, z ≠ 0 → g z⁻¹ = (f z)⁻¹) (z : ℂ) :
    f z = z := by
  have hd : Differentiable ℂ (dslope f 0) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (c := 0) univ_mem).mpr hf.differentiableOn)
  have hl : Tendsto (dslope f 0) (cocompact ℂ) (𝓝 (dslope k 0 0)) := by
    rw [← Metric.cobounded_eq_cocompact]
    have ht : Tendsto (fun x : ℂ => g x⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
      simpa only [hg₀, Function.comp_def] using hg.tendsto.comp tendsto_inv₀_cobounded
    apply ((continuousAt_dslope_same.mpr hk).tendsto.comp ht).congr'
    filter_upwards [tendsto_inv₀_cobounded'.eventually self_mem_nhdsWithin] with x hx
    have hx' : (x : ℂ)⁻¹ ≠ 0 := hx
    have hxn : x ≠ 0 := fun h => hx' (by rw [h, inv_zero])
    have hy : g x⁻¹ ≠ 0 := fun h => hx' ((hi _).symm.trans ((congrArg k h).trans hk₀))
    rw [Function.comp_apply, dslope_of_ne k hy, dslope_of_ne f hxn,
      slope_def_field, slope_def_field, hi, h₀, hk₀, sub_zero, sub_zero, sub_zero, sub_zero,
      hc _ hxn, div_eq_mul_inv, div_eq_mul_inv, inv_inv, mul_comm]
  have h : dslope f 0 z = dslope f 0 1 :=
    (hd.apply_eq_of_tendsto_cocompact z hl).trans (hd.apply_eq_of_tendsto_cocompact 1 hl).symm
  have hh := sub_smul_dslope f 0 z
  rw [h, dslope_of_ne f one_ne_zero, slope_def_field, h₁, h₀] at hh
  simpa using hh.symm

end Surface

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
