import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUnconditionalString
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshOrder
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetActualCompatible
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealPrimitiveComparison

/-! Degree of the fresh cotangent line on actual smooth fibres and the dilaton equation. -/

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



open Forget.Fibre.Orders

theorem fresh_smooth :
    onSmooth hr (C₀ 0).curvature (2 * (g : ℝ) - 2 + n) := by
  intro a y u hp hh
  let C := targetCurve hr a y
  let _ : Smooth C.prestable.projection := hh
  obtain ⟨j,⟨B⟩⟩ := Forget.Fibre.Orders.differential (C := C)
  have ho : ∀ E : Forget.Fibre.Patch (forget hr) C, hasOrder E :=
    fun E r h => E.scalar_order r D₀ (atlas hr) (atlas hr₁) h
  obtain ⟨S,hs,⟨G⟩⟩ := covered B D₀ (atlas hr) (atlas hr₁) ho
  rw [disk_read hr a y S _ hp.ne']
  exact Forget.Fibre.Orders.degree B S S₀ G hs (actual_compatible B S S₀ G) (C₀ 0)

theorem fresh_degree :
    HasDegree T₀ U₀ V₀ (C₀ 0) (2 * (g : ℝ) - 2 + n) :=
  degree_on_smooth hr (C₀ 0) _ (fresh_smooth hr)

theorem from_square (hq : SquareTest T₀ U₀ V₀ C₀ Z₀) : GermForgetful g n :=
  by_two_tests hr (fresh_smooth hr) hq

end Drop

open Drop
attribute [local instance] finiteType

theorem geometricPsi_dilaton (g : ℕ) (d : List ℤ) (h : WP.Stable g d.length) :
    geometricPsi g (1 :: d) = (2 * (g : ℝ) - 2 + d.length) * geometricPsi g d :=
  geometric_dilaton d (markedProjection h) (baseCover h) (cover h)
    (connections h) (sourceConnections h) (divisors h (alongZeros h))
    (atlas h) (atlas (stable_succ h)) h (fresh_degree h)

theorem geometricPsi_compare (P : WP.PsiTheory) (H : Descendant.PrimitiveBoundary) :
    geometricPsi = P.psi :=
  Descendant.compare P H geometricPsi_dilaton

theorem sorted_of_boundary (H : Descendant.PrimitiveBoundary) : SortedDVV :=
  Descendant.sorted H geometricPsi_dilaton

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
