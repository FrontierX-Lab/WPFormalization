import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneVariationDensity

/-! The difference of actual logarithmic Deligne norms for two arbitrary upper metrics. -/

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


variable {hr} (μ ν : SourceMetric hr)
    {W W' : NormalWindows (frames hr)} (hW : AdaptedWindows W) (hW' : AdaptedWindows W')
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

def variation (hx : x ∈ smoothOpen hr i) (S : Sys) (k : Fin S.size) : ℂ → ℝ :=
  let _ := hx.2
  S.variationDensity R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ ν k

theorem separating (hx : x ∈ smoothOpen hr i) :
    ∃ S : Sys, S.Isolates (Set.range (Y).prestable.marks) := by
  let _ := hx.2
  exact exists_isolating hr (forget hr) (Y) D₀ (atlas hr) (atlas hr₁)
    (Set.finite_range _)

theorem deligne_anomaly (hx : x ∈ smoothOpen hr i) (S : Sys)
    (hS : S.Isolates (Set.range (Y).prestable.marks)) :
    (∀ k, Integrable (variation μ ν hx S k)) ∧
      deligneValue ν hW' i x = deligneValue μ hW i x +
        2 * π ^ 2 * ∑ k, ∫ z, variation μ ν hx S k z := by
  let _ := hx.2
  obtain ⟨A, ha⟩ := S.nearby_curvature R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ
  obtain ⟨B, hb⟩ := S.nearby_curvature R₀ hx.1 D₀ (atlas hr) (atlas hr₁) ν
  have h := S.metric_shift R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ ν
    hW.geometric hW'.geometric hS ha hb
  obtain ⟨hi, hE⟩ := S.density_control R₀ hx.1 D₀ (atlas hr) (atlas hr₁) μ ν ha hb
  refine ⟨hi, ?_⟩
  rw [deligneValue_eq ν hW' i hx, deligneValue_eq μ hW i hx, h, mul_add, ← hE]
  rfl

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
