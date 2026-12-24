import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointExtendsNorm

/-! Compute a determinant curvature entry by integrating the marked curvature square. -/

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

variable (μ : SourceMetric hr) (M : BaseMetric hr)

set_option maxHeartbeats 1000000 in
-- Transport the symbol and the relative cover through the forgetful projection.
theorem norm_column (h : ExtendsNorm hr μ M)
    (j : Fin (finite_base hr).choose) (x : RealModel (WP.dimension g n))
    (hp : 0 < ((baseCover hr).normalized R₀ j).realWeight x)
    (hs : Smooth (targetCurve hr j x).prestable.projection) :
    let b := induced hr μ
    let β := (realDiagram S₀).wedge (b 0).curvature (b 0).curvature
    let I := ((baseCover hr).normalized R₀ j).target
    (∀ a p q, Integrable (coefficient (regular hr) D₀ U₀ V₀ β j x a p q) parameterMeasure) ∧
    ∀ i l, columnSum (regular hr) D₀ U₀ V₀ β j x i l =
      (detChern R₀ (frames hr) M).curvature.val I x
        ![Pi.basisFun ℝ (Fin (2 * WP.dimension g n)) i,
          Pi.basisFun ℝ (Fin (2 * WP.dimension g n)) l] := by
  intro b β I
  let u := (baseCover hr).normalized R₀ j
  let p := complexify (WP.dimension g n) x
  have ha : x ∈ (realDiagram R₀).chart u.target := u.inside (u.supportReal hp.ne')
  have hx : p ∈ (domains hr u.target).coordinates.domain := ha
  obtain ⟨V,hV,hM⟩ := h
  obtain ⟨T,A,f,t,hA,hsep,hg⟩ := norm_germ R₀ hx D₀ (atlas hr) (atlas hr₁) μ hV (forget hr)
  let F := (Display.full f A t).potential
  let Y := local_symbol (f := F) f A t hsep EventuallyEq.rfl
  have hc := Mixed.metric_compatible T Y (Equiv.refl _) hx μ hA
    (fun r z => (moving_weight T hx r z).symm) (fun _ _ => rfl)
  refine ⟨fun r i l => (Mixed.from_entry T _ i l Y _ _ (hc i l)).integrable r hp.ne',?_⟩
  intro i l
  refine (Mixed.column_integral T _ i l Y _ _ (hc i l) hp.ne').trans (Eq.symm ?_)
  let U := V.patch u.target p hx
  have ho := U.isOpen.eventually_mem (V.contains u.target p hx)
  have hn : ∀ᶠ y in 𝓝 p, AnalyticAt ℂ U.coeff y ∧ U.coeff y ≠ 0 := by
    filter_upwards [ho] with y hy
    exact ⟨U.analytic _ hy,U.window.nonzero hy⟩
  apply NormGerm.entry M u.target ha hn _ (Display.full f A t).smooth.contDiffAt Y i l
  obtain ⟨B,hB,w,hw,he⟩ := hV u.target p hx
  filter_upwards [hg,ho] with y hy hu
  have hz := smooth_in_window hw (he hs) hu
  exact (hM _ y (U.inside hu) hz).trans (hy (U.inside hu) hz)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
