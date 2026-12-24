import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeRestrict

/-! Identify the cusp curvature and primitive exactly on the smaller presentation. -/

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

local notation "J₀" => Index (families hr₁)
local notation "R₁" => comparisons hr₁
local notation "Z₁" => realDiagram R₁
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "V" => RealModel d₀

open Filter
open scoped _root_.Topology ContDiff

abbrev wideLog : OpenComplexLineConnection (charts hr₁).C (logarithmicLine hr₁) := B₁

theorem source_primitive (η : Physical.Primitive hr₁) :
    ∃ ξ : Primitive hr₁, ((charts hr₁).C.differential 1 ξ) =
      (Physical.regular hr₁ 0 η).val - ((2 * Real.pi ^ 2) • (wideLog hr).curvature) := by
  have he := ((smoothCuspLaw hr₁).add (primitivePotential hr₁ η))
  rw [add_zero] at he
  have hs : smoothSlice hr₁ 0 = smoothCusp hr₁ := by simp [smoothSlice]
  unfold Physical.regular
  rw [hs]
  exact he.difference_exact ((wideLog hr).gaugePotential.scale _)

theorem source_regular (η : Physical.Primitive hr₁) (t : Fin n) :
    ∃ ξ : (Y₀).forms 1, ∀ (i : J₀) (x : V), x ∈ (Y₀).chart i →
      (Physical.regular hr₁ 0 η).val.val i x =
        (ambientForm hr t 0).val.val i x + ((Y₀).differential 1 ξ).val i x := by
  obtain ⟨ζ,hζ⟩ := source_primitive hr η
  refine ⟨limitForm hr ζ,fun i x hx => ?_⟩
  have h₀ : ambientForm hr t 0 = (2 * Real.pi ^ 2) • cotangentForm (sourceLog hr) := by
    simp [ambientForm]
  rw [h₀,limitForm_deriv hr ζ i hx]
  change _ = _ + ((charts hr₁).C.differential 1 ζ).val i x
  rw [hζ]
  change _ = (2 * Real.pi ^ 2) • (sourceLog hr).curvature.val i x +
    ((Physical.regular hr₁ 0 η).val.val i x - (2 * Real.pi ^ 2) • (wideLog hr).curvature.val i x)
  rw [← source_curvature hr i hx]
  change _ = (2 * Real.pi ^ 2) • (wideLog hr).curvature.val i x + _
  abel

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
