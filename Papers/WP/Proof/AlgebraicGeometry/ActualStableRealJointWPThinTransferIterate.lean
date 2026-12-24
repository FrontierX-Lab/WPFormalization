import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferState

/-! Ordered finite differences on all original marked labels and their derivatives. -/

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

def iterate (hr : 2 < 2 * g + n) (ε : ℝ) :
    List (Fin n × ℝ) → (State g n → ℝ) → ℝ
  | [],F => F (first hr)
  | (i,R)::q,F =>
    iterate hr ε q (fun B => F (B.up i ε 0) - F (B.up i ε (R ^ 2 / 2)))

variable (ε : ℝ)

theorem iter_zero (q : List (Fin n × ℝ)) : iterate hr ε q (fun _ => 0) = 0 := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    obtain ⟨i,R⟩ := a
    rw [iterate]
    simp only [sub_zero]
    exact ih

theorem iter_deriv (q : List (Fin n × ℝ)) (f : ℝ → State g n → ℝ) (u : State g n → ℝ)
    (x : ℝ) (h : ∀ B, HasDerivAt (fun y => f y B) (x * u B) x) :
    HasDerivAt (fun y => iterate hr ε q (f y)) (x * iterate hr ε q u) x := by
  induction q generalizing f u with
  | nil => exact h _
  | cons a q ih =>
    obtain ⟨i,R⟩ := a
    simp only [iterate]
    apply ih
    intro B
    rw [mul_sub]
    exact (h _).sub (h _)

end Transfer

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
