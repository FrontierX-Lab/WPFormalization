import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortFree

/-! The marked real twist is continuous and free on the active locus. -/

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


namespace Drop.Cycles
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.Holonomy
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "h₁" => Collision.stable_succ h
local notation "P₀" => actualWPPeripheral g (n+1) h₁
local notation "R₀" => actualWPReference g (n+1) h₁
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)

local notation "π₀" => forgetMarking (P₀) 0
local notation "Q₀" t:max => pairTurn h₁ 0 (Fin.succ t)
local notation "S₀" t:max =>
  Set.ofPred (fun y : U₀ => pairMoment 0 (Fin.succ t) y < turnRadius ^ 2 / 2)


variable (hs : 2 < 2 * g + (n + 1 - 2)) (t : Fin n)
local notation "hneq" => Ne.symm (Fin.succ_ne_zero t)

include hs in
theorem turn_continuous {x : X₀} (hx : π₀ x ∈ S₀ t) (a : ℝ) :
    ContinuousAt (fun z : ℝ × (X₀) => (Q₀ t) z.1 z.2) (a,x) := by
  obtain ⟨D,F,i,hi,hc,hm⟩ := active_model h₁ hs hneq x hx
  have hc' : Continuous (fun z : ℝ × (X₀) => waistTurn F i z.1 z.2) := by
    apply F.chart.isInducing.continuous_iff.mpr
    apply _root_.Topology.IsInducing.subtypeVal.continuous_iff.mpr
    simp only [Function.comp_def,waistTurn_chart,Physical.Origin.raw]
    refine ((F.chart.continuous.comp continuous_snd).subtype_val.fst).prodMk ?_
    apply continuous_pi
    intro k
    by_cases he : k = i
    · simp only [he,↓reduceIte]
      fun_prop
    simp only [ite_eq_right he,add_zero]
    fun_prop
  apply hc'.continuousAt.congr_of_eventuallyEq
  exact (continuous_snd.continuousAt.eventually hm).mono fun z hz => hz.2.2.2 _

include hs in
theorem turn_injective {x : X₀} (hx : π₀ x ∈ S₀ t) {a b : ℝ}
    (he : (Q₀ t) a x = (Q₀ t) b x) : a = b := by
  obtain ⟨D,i,⟨F⟩,hi,hl⟩ := active_frame h₁ hs hneq x hx
  let A : Phase h₁ 0 t.succ := ⟨D,F,i,hi,0⟩
  have hh := congrArg (Physical.Surgery.phase h₁ A) he
  rw [phase_turn h₁ A hs x hl,phase_turn h₁ A hs x hl] at hh
  exact add_left_cancel hh

end Drop.Cycles
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
