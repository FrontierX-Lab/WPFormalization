import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnMass

/-! Integer translations of the phase act by left multiplication on the markings. -/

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

theorem phase_period (k : ℤ) :
    ∃ e : Equiv.Perm B₀, ∀ (b : B₀) (x : X₀),
      rest h A (move (P₀) 0 C₀ (e b) x) = rest h A (move (P₀) 0 C₀ b x) ∧
      phase h A (move (P₀) 0 C₀ (e b) x) = phase h A (move (P₀) 0 C₀ b x) + k := by
  obtain ⟨d,hd⟩ := waistTurn_integer A.F A.j k
  refine ⟨Equiv.mulLeft d,fun b x => ?_⟩
  have hh : move (P₀) 0 C₀ (Equiv.mulLeft d b) x =
      waistTurn A.F A.j k (move (P₀) 0 C₀ b x) :=
    ((C₀).action.mul_smul d b x).trans (hd _).symm
  rw [hh,rest_shift,phase_shift]
  exact ⟨rfl,rfl⟩

def offset (t : ℝ) (x : X₀) : ℝ :=
  ∑' b : B₀, rest h A (move (P₀) 0 C₀ b x) * turnWindow (phase h A (move (P₀) 0 C₀ b x) + t)

theorem offset_period (t : ℝ) (k : ℤ) (x : X₀) : offset h A (k + t) x = offset h A t x := by
  obtain ⟨e,he⟩ := phase_period h A k
  unfold offset
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr (fun b => ?_)
  rw [(he b x).1,(he b x).2,add_assoc]

theorem step_difference {t r : ℝ} (ht : t ∈ Icc (-1) 0) (hr : r ∉ Icc (-1) 1) :
    turnStep (r + t) - turnStep r = 0 := by
  by_cases h : r < -1
  · rw [turnStep,turnStep,Real.smoothTransition.zero_of_nonpos (by linarith [ht.2]),
      Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]
  have hr' : 1 < r := lt_of_not_ge fun hv => hr ⟨not_lt.mp h,hv⟩
  rw [turnStep,turnStep,Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith),sub_self]

theorem offset_unit {t : ℝ} (ht : t ∈ Icc (-1) 0) (x : X₀) :
    offset h A t x = mass h A x := by
  obtain ⟨e,he⟩ := phase_period h A (-1)
  let a (b : B₀) := phase h A (move (P₀) 0 C₀ b x)
  let v (b : B₀) := rest h A (move (P₀) 0 C₀ b x)
  let f (b : B₀) := v b * (turnStep (a b + t) - turnStep (a b))
  have hf : Summable f := by
    obtain ⟨S,hS⟩ := rest_finite h A x
    apply summable_of_ne_finset_zero (s := S)
    intro b hb
    dsimp only [f,v,a]
    rcases hS.self_of_nhds b hb with h|h
    · rw [h,zero_mul]
    rw [step_difference ht h,mul_zero]
  have hh (b : B₀) : v b * turnWindow (a b + t) = massTerm h A b x + (f b - f (e b)) := by
    dsimp only [f,v,a,massTerm,turnWindow]
    rw [(he b x).1,(he b x).2,Int.cast_neg,Int.cast_one,← sub_eq_add_neg,
      add_sub_right_comm _ t 1]
    ring
  change (∑' b, v b * turnWindow (a b + t)) = _
  simp_rw [hh]
  have hg : Summable (fun b => f (e b)) := hf.comp_injective e.injective
  rw [(mass_summable h A x).tsum_add (hf.sub hg),hf.tsum_sub hg,e.tsum_eq f,sub_self,add_zero]
  rfl

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
