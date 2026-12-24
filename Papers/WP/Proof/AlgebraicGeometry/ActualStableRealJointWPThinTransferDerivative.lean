import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferRestrict
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferIterate

/-! The differential of one ordered corner difference is the previous top power. -/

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
theorem tag_fiber (e : Fin p → Fin n) (he : Function.Injective e)
    (w : ClosedTwo hr) (L : Fin p → ℝ) (i : Fin p) (hi : L i = 0) (x : ℝ) (d : ℕ) :
    IC (collisionClass hr (e i) *
      (tagUpper hr e w L + (x ^ 2 / 2) • (-collisionClass hr (e i))) ^ d) =
    actualIntegral hr (tagBase hr e w (update L i x) ^ d) := by
  refine (congrArg (IC) (@restrict_pow _ (Y₀).evenCohomologyCommRing _ _ _
    (tag_restrict hr e he w L i hi x) d)).trans ?_
  rw [← map_pow]
  exact collision_push hr (e i) _

set_option synthInstance.maxHeartbeats 160000 in
-- Resolve the graded quotient structures for the two rings.
set_option maxHeartbeats 1500000 in
-- The canonical charts and their smaller open domains carry different ring instances.
theorem tag_deriv (e : Fin p → Fin n) (he : Function.Injective e)
    (w : ClosedTwo hr) (L : Fin p → ℝ) (i : Fin p) (hi : L i = 0) (x : ℝ) :
    HasDerivAt (sourceMass hr e w L (e i))
      (-(actualIntegral hr (tagBase hr e w (update L i x) ^ WP.dimension g n) /
        (WP.dimension g n).factorial)) (x ^ 2 / 2) := by
  rw [← tag_fiber hr e he w L i hi x]
  exact @normalized_deriv _ (Y₀).evenCohomologyCommRing (Y₀).evenCohomologyAlgebra
    (tagUpper hr e w L) (collisionClass hr (e i)) (WP.dimension g n) IC (x ^ 2 / 2)

theorem State.gain (B : State g p) (L : Fin p → ℝ) (i : Fin p) (hi : L i = 0)
    (ε x : ℝ) :
    HasDerivAt (fun y => (B.up i ε 0).mass L - (B.up i ε (y ^ 2 / 2)).mass L)
      (x * B.mass (update L i x)) x := by
  have h₁ : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
    convert ((hasDerivAt_id' x).pow 2).div_const 2 using 1
    norm_num
  have hd := ((tag_deriv B.hs B.e B.valid B.w L i hi x).comp x h₁).const_sub
    ((B.up i ε 0).mass L)
  rw [neg_mul,neg_neg,mul_comm] at hd
  simp_rw [mass_up] at hd ⊢
  exact hd

end Transfer

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
