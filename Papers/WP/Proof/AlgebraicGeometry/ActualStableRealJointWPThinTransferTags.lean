import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferState

/-! Read the lifted correction and all marked directions in the source cohomology. -/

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

local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "W₀" => exceptionWeight (baseCover hr) V₀ T₀

def represent : (Y₀).closedForms 2 →ₗ[ℝ] (Y₀).evenCohomologyRing :=
  (DirectSum.lof ℝ ℕ (Y₀).evenClass 1).comp ((Y₀).exactForms 2).mkQ

theorem pull_form (w : ClosedTwo hr) :
    represent hr ((T₀).map.closed 2 w) = (T₀).map.pull (regard hr w) := by
  let x := ((Z₀).exactForms 2).mkQ w
  exact (congrArg (DirectSum.of (Y₀).evenClass 1)
    ((T₀).map.quotient_mk 1 w).symm).trans ((T₀).map.pull_of 1 x).symm

def tagUpper (e : Fin p → Fin n) (w : ClosedTwo hr) (L : Fin p → ℝ) :
    (Y₀).evenCohomologyRing :=
  ((2 * Real.pi ^ 2) • (sourceLog hr).inEvenRing + (T₀).map.pull (regard hr w)) +
    ∑ k, (L k ^ 2 / 2) • (C₀ (e k).succ).inEvenRing

set_option synthInstance.maxHeartbeats 160000 in
-- Resolve the graded quotient structures for the two rings.
set_option maxHeartbeats 1500000 in
-- The canonical charts and their smaller open domains carry different ring instances.
theorem tag_class (e : Fin p → Fin n) (w : ClosedTwo hr) (L : Fin p → ℝ)
    (i : Fin n) (ε t : ℝ) :
    represent hr (tagSource hr e w L i ε t) =
      tagUpper hr e w L + t • (-collisionClass hr i) := by
  have he : represent hr (cotangentForm (localized hr i ε)) = collisionClass hr i :=
    (W₀ i).nearZero_class (sectionAt hr i) (E₀ i) ε
  rw [tagSource,tagUpper,map_add,map_add,map_add,map_smul,map_smul,map_neg,he,
    pull_form,map_sum,← add_assoc,add_right_comm]
  simp_rw [map_smul]
  rfl

end Transfer

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
