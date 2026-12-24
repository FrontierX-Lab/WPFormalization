import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPathComparison

/-! Translate the underlying marked representation classes without choosing new twist origins. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

open scoped Manifold
namespace Origin

local notation "Test" => Set ((V → X₀) × V)

namespace Observation

def shift (x : X₀) (t : L₀) : X₀ :=
  F.chart.symm ⟨((F.chart x).val.1,raw F x + t),(F.chart x).property⟩

theorem shift_chart (x : X₀) (t : L₀) :
    (F.chart (shift F x t)).val = ((F.chart x).val.1, raw F x + t) := by
  rw [shift,Homeomorph.apply_symm_apply]

theorem shift_zero (x : X₀) : shift F x 0 = x := by
  apply F.chart.injective
  apply Subtype.ext
  rw [shift_chart,add_zero]
  rfl

theorem shift_injective (x : X₀) : Function.Injective (shift F x) := by
  intro t r h
  have he := congrArg (raw F) h
  rw [raw,raw,shift_chart,shift_chart] at he
  exact add_left_cancel he

theorem shift_add (x : X₀) (s t : L₀) : shift F x (s + t) = shift F (shift F x s) t := by
  apply F.chart.injective
  apply Subtype.ext
  simp only [shift_chart,raw,add_assoc]

theorem shift_gap (x y : X₀) (h : logs D x = logs D y) :
    shift F x (raw F y - raw F x) = y := by
  apply F.chart.injective
  apply Subtype.ext
  rw [shift_chart,add_sub_cancel]
  refine Prod.ext ?_ rfl
  funext i
  have hi := congrFun h i
  have h₁ := (F.chart x).property i
  have h₂ := (F.chart y).property i
  rw [logs,logs,← chart_length F,← chart_length F] at hi
  simpa only [Real.exp_log h₁,Real.exp_log h₂] using congrArg Real.exp hi

theorem move_step (x : X₀) (t : L₀) (i : Fin d₀) (r : ℝ) :
    Moves D i (shift F x t) (shift F x (Function.update t i (t i + r))) r := by
  obtain ⟨y,hy,_⟩ := Moves.exists_unique F i (shift F x t) r
  have he : y = shift F x (Function.update t i (t i + r)) := by
    obtain ⟨σ,hσ,rfl⟩ := hy
    have hn := F.actualTwist _ _ _ _ hσ
    rw [rep_class,shift_chart] at hn
    apply F.chart.injective
    apply Subtype.ext
    rw [hn,shift_chart]
    refine Prod.ext rfl ?_
    funext j
    by_cases h : j = i
    · simp [h,add_assoc]
    simp [h]
  exact he ▸ hy

end Observation

end Origin

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
