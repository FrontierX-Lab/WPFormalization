import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFibreMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFibreJacobian

/-! The four-point current comparison in the original chart, with native hyperbolic norm. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)


local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "U₄" => Surface.genusZero_uniformizes h₄
open Surface.Sphere

variable (μ : SourceMetric h₄) {W : NormalWindows (frames h₄)} (hW : AdaptedWindows W)

local notation "I₄" => Index (families h₄)
local notation "R₄" => RealModel (WP.dimension 0 4)
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)
local notation "v₄" => interiorValue μ fourMetric hW

theorem four_class
    (hs : ∀ i, ∀ x ∈ smoothOpen h₄ i, ContDiffAt ℝ ∞ (v₄ i) x)
    (he : ∀ i, ∀ x ∈ smoothOpen h₄ i, 0 < intrinsic i x ![e₄, r₄] ∧
      leviCoefficient (v₄ i) x = intrinsic i x ![e₄, r₄])
    (hb : ∀ i, ∀ p ∈ (charts h₄).C.chart i, p ∉ smoothOpen h₄ i →
      ∃ B : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen h₄ i → ‖v₄ i x‖ ≤ B) :
    HasCuffClass h₄ (cohomologyData 0 4) :=
  four_jacobian_bounded (four_invariant μ hW) hs ((pointed_iff _).mpr he) hb

open Extension

theorem four_raw (i : I₄) (x : R₄) (hx : x ∈ smoothOpen h₄ i)
    (S : Forget.Fibre.System (forget h₄) ((domains h₄).curve i (complexify _ x))) :
    v₄ i x = deligneValue μ hW i x + 2 * π ^ 2 * ∑ k, ∫ z, rawDensity μ U₄ hx S k z := by
  rw [four_value, raw_formula μ U₄ hW hx S (raw_integrable μ U₄ hx S)]

theorem four_regular_part (hf : FlatAtSites h₄ (forget h₄).nodeLocus μ)
    (i : I₄) {p : R₄} (hp : p ∈ (charts h₄).C.chart i) :
    ∃ f : R₄ → ℝ, ContDiffAt ℝ ∞ f p ∧
      ∀ᶠ x in 𝓝 p, ∀ (hx : x ∈ smoothOpen h₄ i)
      (S : Forget.Fibre.System (forget h₄) ((domains h₄).curve i (complexify _ x))),
        v₄ i x = f x + 2 * π ^ 2 * ∑ k, ∫ z, rawDensity μ U₄ hx S k z := by
  obtain ⟨f, ha, he⟩ := deligneValue_germ μ hW (by decide) hf i hp
  refine ⟨f, ha, ?_⟩
  filter_upwards [he] with x h hx S
  rw [four_raw μ hW i x hx S, h hx]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
