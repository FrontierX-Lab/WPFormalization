import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetContract
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetAtlas

/-! Lifts along any short external geodesic fix both functions on each supported chart. -/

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

local notation "d₀" => WP.dimension g n
open Boundary

variable {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}
    {x : RealModel (WP.dimension g n)} {τ : RealModel (WP.dimension g n)}
local notation "J" => Outside.curves (P₀) p q

theorem sheet_axes (A : Phase h p q) (b : B₀) (hm : Represented m x)
    (Ω : Alt d₀ 2) (hn : liouville Ω ≠ 0) (hc : AllRecharts h m x Ω)
    (w : J) (hw : Outside.distance (m x) w.val ≤ 1 / 8)
    (hτ : ∀ v, Ω ![τ, v] = -(Outside.distance (m x) w.val *
      fderiv ℝ (fun y => Outside.distance (m y) w.val) x v))
    (hz : sheetRest h A (move (P₀) 0 C₀ b (m x)) ≠ 0) :
    fderiv ℝ (sheetRest h A ∘ move (P₀) 0 C₀ b ∘ m) x τ = 0 ∧
      fderiv ℝ (phase h A ∘ move (P₀) 0 C₀ b ∘ m) x τ = 0 := by
  let n' := move (P₀) 0 C₀ b ∘ m
  have hgate : Outside.gate A.D p q (n' x) ≠ 0 := right_ne_zero_of_mul hz
  obtain ⟨l,hl,he⟩ := Outside.gate_reads A.D A.j A.based b (m x) hgate w hw
  obtain ⟨F,hF,hΩ⟩ := hc b A.D A.F
  obtain ⟨_,c,h₀,hd,ht⟩ := transfer_lift h F hF Ω hΩ hn l
    (fun y => Outside.distance (m y) w.val) (Eventually.of_forall fun y => (he (m y)).symm)
    τ hτ A.F
  obtain ⟨hr,hp⟩ := (sheetTurn_plot_regular h (p := p) (q := q) hm).2 A b
  have hs : cuff A.D l (n' x) < 1 / 2 := (he _).trans_lt (hw.trans_lt (by norm_num))
  refine ⟨along_waist h A.F l h₀ hd ht (sheetRest h A) hr
    (Eventually.of_forall fun t => sheetRest_turn h A (n' x) l hs t),?_⟩
  apply along_waist h A.F l h₀ hd ht (phase h A) hp
  refine Eventually.of_forall fun t => ?_
  unfold phase
  rw [waistTurn_cuff,waistTurn_change A.F (intrinsicFN A.F)]
  simp only [raw,waistTurn_chart,ite_eq_right (Ne.symm hl),add_zero]

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
