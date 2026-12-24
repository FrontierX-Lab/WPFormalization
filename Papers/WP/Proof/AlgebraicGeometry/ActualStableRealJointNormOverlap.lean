import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNormGluing

/-! Compatibility on all chart overlaps follows from the smooth locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)

open Forget Pieces Forget.Descent
open Collision (stable_succ dimension_succ markedLine)
open Collision.FibrePatch
namespace Drop

local notation "hr₁" => stable_succ hr

attribute [local instance] finiteType
local notation "R₀" => comparisons hr
local notation "S₀" => arrows hr
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

open MeasureTheory
local notation "T₀" => markedProjection hr
local notation "D₀" => dimension_succ hr
local notation "C₀" => sourceConnections hr
local notation "Z₀" => logarithmicConnection hr

local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "D" => subdivision D₀ U₀ V₀ (regular hr)

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative AtlasUnion WP.External.TopPairing
open Moving.FibreIntegral.Relative.Density Forget.Fibre.System

namespace Extension

local notation "d" => WP.dimension g n
local notation "I" => Index (families hr)

variable {i : Index (families hr)} {x : Model (WP.dimension g n)}

variable (μ : SourceMetric hr) {V : NormalWindows (frames hr)} (hV : AdaptedWindows V)

variable (h : AcrossNodes hr μ hV)

local notation "N" => value hr μ hV h
local notation "L" => detLine R₀ (frames hr)

theorem overlap (b : Arrow R₀) (hx : x ∈ (diagram R₀).overlap b) :
    N b.i x = Complex.normSq ((L).changeFrame b x) * N b.j ((diagram R₀).arrow b x) := by
  have h₁ := b.branch.source hx
  have h₂ := b.branch.target (b.branch.change.map_source hx)
  have hu := ((diagram R₀).overlapOpen b).mem_nhds hx
  have hc := (((diagram R₀).smooth b).contDiffAt hu).continuousAt
  have hl := (((L).smooth b).contDiffAt hu).continuousAt
  have hr' : ContinuousAt (fun y => Complex.normSq ((L).changeFrame b y) *
      N b.j ((diagram R₀).arrow b y)) x :=
    (Complex.continuous_normSq.continuousAt.comp hl).mul
      ((smooth_at hr μ hV h h₂).continuousAt.comp hc)
  apply eq_at hr (i := b.i) (smooth_at hr μ hV h h₁).continuousAt hr'
  filter_upwards [hu] with y hy
  have ha := b.branch.source hy
  have hb := b.branch.target (b.branch.change.map_source hy)
  refine ⟨ha,fun hs => ?_⟩
  obtain ⟨e,he⟩ := exists_iso_of_point ha hb (b.branch.left y hy) (b.branch.right y hy)
  have hs' : Smooth ((domains hr).curve b.j (b.branch.change y)).prestable.projection := by
    rw [← (Groupoid.inv e).hom_over]
    infer_instance
  change N b.i y = Complex.normSq ((L).changeFrame b y) * N b.j (b.branch.change y)
  rw [(value_at hr μ hV h ha).2 hs,(value_at hr μ hV h hb).2 hs']
  have ht := smoothNorm_change R₀ hb D₀ (atlas hr) (atlas hr₁) μ ha e (forget hr)
    hV.geometric hV.geometric
  rw [← detFactor_point ha hb e (frames hr) he] at ht
  exact ht

end Extension
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
