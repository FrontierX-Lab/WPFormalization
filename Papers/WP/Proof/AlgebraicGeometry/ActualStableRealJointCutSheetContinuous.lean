import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetPlot

/-! Continuity of the modified weights on the marked space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}

open Holonomy

local notation "L₀" => I₀ → ℝ

variable (A : Phase h p q)


theorem sheetRest_continuous : Continuous (sheetRest h A) := by
  have hg : Continuous (Outside.gate A.D p q) := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨T,hT⟩ := Outside.gate_local A.D p q x
    have hs : Continuous (fun z => ∏ w ∈ T, Outside.factor A.D z w.val) := by
      refine continuous_finsetProd T fun w _ => ?_
      unfold Outside.factor
      by_cases hl : Outside.listed A.D w.val
      · simp only [hl,↓reduceIte]
        exact continuous_const
      simp only [hl,↓reduceIte]
      exact (Weak.rise_smooth _).continuous.comp (Outside.distance_continuous w)
    exact hs.continuousAt.congr_of_eventuallyEq (hT.mono fun _ h => h.2)
  let J (x : X₀) := ((intrinsicFN A.F).chart x).val.1
  have hj : Continuous J := (intrinsicFN A.F).chart.continuous.subtype_val.fst
  have he : sheetRest h A = fun x => turnRest A.j A.level (J x) 0 * Outside.gate A.D p q x := by
    funext x
    have hh : J x = fun i => cuff A.D i x := funext (chart_length (intrinsicFN A.F) x)
    rw [hh]
    rfl
  rw [he,continuous_iff_continuousAt]
  intro x
  have h₀ : ContDiffAt ℝ ∞ (fun y : L₀ => turnRest A.j A.level y 0) (J x) :=
    turnRest_regular (r := fun _ => 0) le_rfl A.j A.level (contDiffAt_pi.mp contDiffAt_id)
      (fun _ => contDiffAt_const) (((intrinsicFN A.F).chart x).property)
  exact (h₀.continuousAt.comp hj.continuousAt).mul hg.continuousAt

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
