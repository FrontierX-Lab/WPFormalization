import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeRegular
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraicMaps

/-! A nonconstant holomorphic map has isolated fibres in the actual disk atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {Y Z : Physical.Object g n} [Smooth Y.prestable.projection] [Smooth Z.prestable.projection]
    {f : Surface hr Y → Surface hr Z}
local notation "X" => Y.prestable.curve
local notation "T" => Z.prestable.curve
local notation "p" => Y.prestable.projection
local notation "q" => Z.prestable.projection
local notation "M" => Surface hr Y
local notation "N" => Surface hr Z

open IsManifold

theorem local_fibre (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) (x : M) :
    (∀ᶠ y in 𝓝 x, f y = f x) ∨ ∀ᶠ y in 𝓝 x, f y = f x → y = x := by
  obtain ⟨D,hD⟩ := covered hr Y x
  obtain ⟨B,hB⟩ := covered hr Z (f x)
  let e := diskChart hr Y D
  let u := diskChart hr Z B
  have hu : u ∈ maximalAtlas 𝓘(ℂ) ∞ (N) := subset_maximalAtlas (in_atlas hr Z B)
  have ha : AnalyticAt ℂ ((u ∘ f) ∘ e.symm) (e x) := (hol_iff D hD (f := u ∘ f)).mp
    (((contMDiffAt_of_mem_maximalAtlas hu hB).of_le (by simp)).comp x
      ((hf x).of_le (by simp)))
  have he : Tendsto e (𝓝 x) (𝓝 (e x)) := (e.continuousAt hD).tendsto
  rcases ha.eventually_eq_or_eventually_ne (analyticAt_const (v := u (f x))) with h|h
  · left
    filter_upwards [he.eventually h,e.open_source.eventually_mem hD,
      (hf x).continuousAt.eventually (u.open_source.eventually_mem hB)] with y hy hw hv
    apply u.injOn hv hB
    simpa only [Function.comp_apply,e.left_inv hw] using hy
  right
  filter_upwards [he.eventually (eventually_nhdsWithin_iff.mp h),
    e.open_source.eventually_mem hD] with y hy hw hv
  by_contra hn
  exact hy (fun h => hn (e.injOn hw hD h))
    (by simp only [Function.comp_apply,e.left_inv hw,hv])

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
