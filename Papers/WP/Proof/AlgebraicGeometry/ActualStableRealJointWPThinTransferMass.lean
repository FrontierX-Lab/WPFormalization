import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferTags

/-! Read the lifted correction on the chosen compact marked projection. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff
open ComplexEtale Pieces Forget Forget.Descent
open Collision (stable_succ)

namespace Transfer

open Drop Physical OpenSmoothChartArrows MeasureTheory WP.External
variable {g n p : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "R₁" => comparisons hr₁
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "Z₁" => realDiagram R₁
local notation "V₀" => cover hr
local notation "T₀" => markedProjection hr
local notation "d₀" => WP.dimension g (n + 1)

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open WP.External.TopPairing
local notation "J₀" => Index (families hr₁)
local notation "V" => RealModel d₀
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "A₁" => Cutoffs.connection (FiniteCover.cutoffs (fullCover hr)) (R₁)

open Function WP.Analysis.DifferentialPolynomials
local notation "Z₀" => realDiagram (comparisons hr)
local notation "C₀" => sourceConnections hr

set_option synthInstance.maxHeartbeats 160000 in
-- Resolve the graded quotient structures for the two rings.
set_option maxHeartbeats 1500000 in
-- The canonical charts and their smaller open domains carry different ring instances.
def State.mass (B : State g p) (L : Fin p → ℝ) :=
  actualIntegral B.hs (tagBase B.hs B.e B.w L ^ WP.dimension g B.m) /
    (WP.dimension g B.m).factorial

set_option synthInstance.maxHeartbeats 160000 in
-- Resolve the graded quotient structures for the two rings.
set_option maxHeartbeats 1500000 in
-- The canonical charts and their smaller open domains carry different ring instances.
theorem mass_start (L : Fin n → ℝ) : (first hr).mass L = boundaryValue g n L := by
  have he : tagBase hr id 0 L = boundaryClass hr L := by
    rw [tagBase,map_zero,add_zero]
    rfl
  exact (congrArg (fun a : Carrier hr => actualIntegral hr (a ^ WP.dimension g n) /
    (WP.dimension g n).factorial) he).trans (boundary_integral hr L)

set_option synthInstance.maxHeartbeats 160000 in
-- Resolve the graded quotient structures for the two rings.
set_option maxHeartbeats 1500000 in
-- The canonical charts and their smaller open domains carry different ring instances.
def sourceMass (e : Fin p → Fin n) (w : ClosedTwo hr) (L : Fin p → ℝ)
    (i : Fin n) (t : ℝ) :=
  IC ((tagUpper hr e w L + t • (-collisionClass hr i)) ^ (WP.dimension g n + 1)) /
    (WP.dimension g n + 1).factorial

set_option synthInstance.maxHeartbeats 160000 in
-- Resolve the graded quotient structures for the two rings.
set_option maxHeartbeats 1500000 in
-- The canonical charts and their smaller open domains carry different ring instances.
theorem mass_lift (e : Fin p → Fin n) (w : ClosedTwo hr) (L : Fin p → ℝ)
    (i : Fin n) (ε t : ℝ) :
    actualIntegral hr₁ (tagBase hr₁ (Fin.succ ∘ e) (project hr i ε t w) L ^ d₀) /
      (d₀).factorial = sourceMass hr e w L i t := by
  rw [← lift_tags hr e w L]
  refine (congrArg (· / ((d₀).factorial : ℝ))
    (lift_integral hr (tagSource hr e w L i ε t))).trans ?_
  change IC (represent hr (tagSource hr e w L i ε t) ^ d₀) / (d₀).factorial = _
  rw [tag_class]
  exact congrArg (fun d : ℕ =>
    IC ((tagUpper hr e w L + t • (-collisionClass hr i)) ^ d) / d.factorial)
    (Collision.dimension_succ hr)

theorem State.mass_up (B : State g p) (L : Fin p → ℝ) (i : Fin p) (ε t : ℝ) :
    (B.up i ε t).mass L = sourceMass B.hs B.e B.w L (B.e i) t :=
  mass_lift B.hs B.e B.w L (B.e i) ε t

end Transfer

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
