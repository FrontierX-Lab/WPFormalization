import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetMass

/-! Integer reindexing and continuous shifts of the phase window. -/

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

def sheetOffset (t : ℝ) (x : X₀) : ℝ :=
  ∑' b : Sheet h A, b.val.1 x * turnWindow (b.val.2 x + t)

theorem sheetOffset_period (t : ℝ) (k : ℤ) (x : X₀) : sheetOffset h A (k + t) x = sheetOffset h A
  t x := by
  obtain ⟨e,he⟩ := sheet_shift h A k
  unfold sheetOffset
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr (fun b => ?_)
  rw [(he b x).1,(he b x).2,add_assoc]

theorem sheetOffset_unit {t : ℝ} (ht : t ∈ Icc (-1) 0) (x : X₀) :
    sheetOffset h A t x = sheetMass h A x := by
  obtain ⟨e,he⟩ := sheet_shift h A (-1)
  let a (b : Sheet h A) := b.val.2 x
  let v (b : Sheet h A) := b.val.1 x
  let f (b : Sheet h A) := v b * (turnStep (a b + t) - turnStep (a b))
  have hf : Summable f := by
    obtain ⟨S,hS⟩ := sheetRest_finite h A x
    apply summable_of_ne_finset_zero (s := S)
    intro b hb
    dsimp only [f,v,a]
    rcases hS.self_of_nhds b hb with h|h
    · rw [h,zero_mul]
    rw [step_difference ht h,mul_zero]
  have hh (b : Sheet h A) : v b * turnWindow (a b + t) = sheetMassTerm h A b x + (f b - f (e b))
    := by
    dsimp only [f,v,a,sheetMassTerm,turnWindow]
    rw [(he b x).1,(he b x).2,Int.cast_neg,Int.cast_one,← sub_eq_add_neg,
      add_sub_right_comm _ t 1]
    ring
  change (∑' b, v b * turnWindow (a b + t)) = _
  simp_rw [hh]
  have hg : Summable (fun b => f (e b)) := hf.comp_injective e.injective
  rw [(sheetMass_summable h A x).tsum_add (hf.sub hg),hf.tsum_sub hg,e.tsum_eq f,sub_self,add_zero]
  rfl

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
