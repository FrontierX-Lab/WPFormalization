import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendProbe
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendSweep
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointQuinticShortPair

/-! The second coefficient of the physical deficit detects the two-three separating cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Descendant Physical Physical.Weak Drop.MeasuredCut Quintic
open Filter
open scoped _root_.Topology

local notation "H" => (by decide : 2 < 2 * 3 + (0 + 1))
local notation "N" => (0 : Fin 1 → ℝ)
local notation "B" => 2 * Real.pi ^ 2

theorem probe_primitive {a : ℝ} (ha : 0 < a) :
    (∑ i : Fin 8, probeWeight a 1 i * primitive (positiveNode a i)) = B ^ 6 / 288 := by
  have h (k : ℕ) (hk : k < 8) (c : ℝ) :
      (∑ i : Fin 8, probeWeight a 1 i * (c * positiveNode a i ^ (k + 1))) =
        c * (if 1 = k then 1 else 0) := by
    rw [← probe_power ha 1 k hk,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have e (t : ℝ) : primitive t =
      B ^ 6 / 288 * t ^ (1+1) + B ^ 5 / 144 * t ^ (2+1) +
      B ^ 4 / 192 * t ^ (3+1) + B ^ 3 / 720 * t ^ (4+1) := by
    unfold primitive
    dsimp only
    ring
  simp_rw [e,mul_add,Finset.sum_add_distrib]
  rw [h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)]
  norm_num

local notation "D" => Drop.MeasuredCut.deficit (g := 3) (n := 1) H 0
local notation "C" => Drop.capVolume (g := 3) H 0 N

set_option maxHeartbeats 1600000 in
-- Use the physical measure at the positive square root, before interpolation.
theorem deficit_gap {R b : ℝ} (hl : R ≤ 1 / 2) (hh : R ≤ ShortExit.bound)
    (hr : 0 < R) (hb : 0 < b) (hu : b ≤ R ^ 2 / 2) :
    D b - (C 0 - C b) = weightedResidual * primitive b := by
  let s := Real.sqrt (2*b)
  have hs : 0 < s := by unfold s; positivity
  have e : s ^ 2 / 2 = b := by
    unfold s
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2*b)]
    ring
  have h : s ≤ R := by nlinarith only [hr,hs,e,hu]
  have hz : mixedGap topologicalPsiTheory 3 [4,4] 0 = weightedResidual := by
    simpa [mixedGap,KMZ.mass,backgrounds_zero,backgroundDegrees,signed] using
      defect_eq topologicalPsiTheory
  have ht := cut_error topologicalPsiTheory hs (h.trans hl) (h.trans hh)
  rw [hz] at ht
  rw [← e]
  unfold Drop.MeasuredCut.deficit
  rw [sub_sub_sub_cancel_left]
  exact ht

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
