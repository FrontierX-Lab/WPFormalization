import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPairComplement

/-! The exact two-pair error after accounting for both single-pair comparisons. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open WP.External WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open MeasureTheory Filter Set Function
open scoped ENNReal UpperHalfPlane

open Graft PairList Sweep Physical.Surgery
open Cutting WP.Analysis.DifferentialPolynomials
open ComplexEtale ComplexEtale.Forget
open Collision (stable_succ)

namespace TwoCaps

variable {g n : ℕ} (hs : 2 < 2 * g + n) (i j : Fin n) (R S : ℝ)

local notation "hs₁" => stable_succ hs
local notation "Z" => (0 : Fin n → ℝ)
local notation "Z₁" => (0 : Fin (n + 1) → ℝ)


variable (hg : 3 ≤ g) (h : i ≠ j)
    (hR : 0 < R ∧ R ≤ 1 / 2 ∧ R ≤ ShortExit.bound)
    (hS : 0 < S ∧ S ≤ 1 / 2 ∧ S ≤ ShortExit.bound)

def chosenPairs : Pairs (root hg (n + 2)) 2 :=
  indices hg (Nat.zero_lt_of_lt i.isLt) [(i,R),(j,S)]
    (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hR
      obtain rfl := List.mem_singleton.mp hz
      exact hS)
    (by simp [h])

theorem double_defect :
    exteriorMass hg (chosenPairs i j R S hg h hR hS) R S - both hs i j R S =
      (boxIntegral (labelMass g n) [(i,R),(j,S)] 0 -
        boxIntegral (boundaryValue g n) [(i,R),(j,S)] 0)
      - marginalGap hs i.succ R - marginalGap hs j.succ S := by
  refine (defect hs i j R S hg h hR hS _).trans ?_
  congr 3
  exact raw_joint_mass hg (Nat.zero_lt_of_lt i.isLt) [(i,R),(j,S)] _ _

theorem compare (h₁ : marginalGap hs i.succ R = 0) (h₂ : marginalGap hs j.succ S = 0) :
    exteriorMass hg (chosenPairs i j R S hg h hR hS) R S = both hs i j R S ↔
      boxIntegral (labelMass g n) [(i,R),(j,S)] 0 =
        boxIntegral (boundaryValue g n) [(i,R),(j,S)] 0 := by
  rw [← sub_eq_zero,double_defect hs i j R S hg h hR hS,h₁,h₂,sub_zero,sub_zero,sub_eq_zero]

end TwoCaps

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
