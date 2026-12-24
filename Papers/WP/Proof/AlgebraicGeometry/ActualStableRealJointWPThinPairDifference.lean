import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPairAxes

/-! Mixed exterior differences without requiring any comparison on the axes. -/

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
    (A : Pairs (root hg (n + 2)) 2)
    (hR : 0 < R ∧ R ≤ 1 / 2 ∧ R ≤ ShortExit.bound)
    (hS : 0 < S ∧ S ≤ 1 / 2 ∧ S ≤ ShortExit.bound)

def errorAt (A : Pairs (root hg (n + 2)) 2) (R S : ℝ) :=
  exteriorMass hg A R S - both hs i j R S

include h hR hS in
theorem mixed_defect :
    boxIntegral (labelMass g n) [(i,R),(j,S)] 0 -
      boxIntegral (boundaryValue g n) [(i,R),(j,S)] 0 =
    errorAt hs i j hg A R S - errorAt hs i j hg A R 0 - errorAt hs i j hg A 0 S := by
  have hr : rectangle [(i,R),(j,S)] := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hR
    obtain rfl := List.mem_singleton.mp hz
    exact hS
  have hm := prescribed_mass hg (Nat.zero_lt_of_lt i.isLt) [(i,R),(j,S)]
    hr (by simp [h]) A
  change ((root hg (n + 2)).ν (raw _ [R,S] A)).toReal = _ at hm
  rw [errorAt,errorAt,errorAt,right_gap hs i j R hg h A hR,left_gap hs i j S hg A hS,
    defect hs i j R S hg h hR hS A,hm]
  ring

include h hR hS in
theorem comparison :
    boxIntegral (labelMass g n) [(i,R),(j,S)] 0 =
      boxIntegral (boundaryValue g n) [(i,R),(j,S)] 0 ↔
    errorAt hs i j hg A R S = errorAt hs i j hg A R 0 + errorAt hs i j hg A 0 S := by
  rw [← sub_eq_zero,mixed_defect hs i j R S hg h A hR hS,sub_sub,sub_eq_zero]

end TwoCaps

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
