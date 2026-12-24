import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCapOpen

/-! Matched normalized weights for the shrunken stabilization and original source charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

def fullCutoff (u : Pieces.Cutoff (source hr)) : Pieces.Cutoff (domains hr₁) :=
  ⟨u.target, u.support, u.compact, u.inside.trans (((select hr).choose u.target).inside),
    u.weight, u.smooth, u.nonneg, u.supported⟩

def fullCover : (domains hr₁).FiniteCover (finite hr).choose where
  piece b := fullCutoff hr ((V₀).piece b)
  covers i z _ := by
    obtain ⟨j, x, hx, ⟨a⟩⟩ := (source hr).covers (atlas hr₁) ((domains hr₁).curve i z)
    obtain ⟨b, hb⟩ := (V₀).covers j x hx
    exact ⟨b, (fullCutoff hr ((V₀).piece b)).active_transfer (i := j) (x := x) a hb⟩

theorem full_total (j : Index (families hr₁)) {z : Model d₀}
    (hz : z ∈ ((source hr) j).coordinates.domain) :
    (fullCover hr).total (comparisons hr₁) j z = (V₀).total S₀ j z := by
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mass_sheets (comparisons hr₁) _ (((select hr).choose j).inside hz),
    mass_sheets S₀ _ hz]
  rfl

theorem full_weight (b : Fin (finite hr).choose) (x : RealModel d₀) :
    ((fullCover hr).normalized (comparisons hr₁) b).realWeight x =
      ((V₀).normalized S₀ b).realWeight x := by
  let u := (V₀).piece b
  let z := complexify d₀ x
  change u.weight z / (fullCover hr).total (comparisons hr₁) u.target z =
    u.weight z / (V₀).total S₀ u.target z
  by_cases h : u.weight z = 0
  · rw [h, zero_div, zero_div]
  rw [full_total hr _ (u.inside (u.supported _ h))]

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
