import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstProbe
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSingleAxis

/-! The signed difference at every sufficiently small positive physical radius. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Descendant Physical Physical.Weak Drop.MeasuredCut Quintic
open Filter
open scoped _root_.Topology

open Set

variable {g n : ℕ} (h : 2 < 2 * g + (n + 1))
local notation "d₀" => WP.dimension g (n + 1)
local notation "d₁" => WP.dimension g (n + 1 + 1)
local notation "Z" => (0 : Fin (n + 1) → ℝ)
local notation "U" => Function.update (Z) 0
local notation "N" => WP.boundaryVolumeModel topologicalPsiTheory
local notation "B" => 2 * Real.pi ^ 2
local notation "D" => Drop.MeasuredCut.deficit (g := g) (n := n + 1) h 0
local notation "C" => Drop.capVolume (g := g) h 0 Z

def axisCost (g n k : ℕ) : ℝ :=
  -(B ^ (WP.dimension g (n + 1) - k) / k.factorial) *
    mixedGap topologicalPsiTheory g (k :: List.replicate n 0) (WP.dimension g (n + 1) - k)

theorem axis_cost_integral {R : ℝ} (hr : 0 < R) (hl : R ≤ 1 / 2)
    (hh : R ≤ ShortExit.bound) :
    C (R ^ 2 / 2) - ShortExit.outside (g := g) (n := n) h 0 R =
      stepMass (d₀ + 1) (axisCost g n) (R ^ 2 / 2) := by
  obtain ⟨hu,hv⟩ := analytic_axis g 0 (Z)
  have hf : Continuous (fun x : ℝ => x * boundaryValue g (n + 1) ((U) x)) :=
    continuous_id.mul (continuous_iff_continuousAt.mpr fun x => (hu x trivial).continuousAt)
  have hg : Continuous (fun x : ℝ => x * (N) g (n + 1) ((U) x)) :=
    continuous_id.mul (continuous_iff_continuousAt.mpr fun x => (hv x trivial).continuousAt)
  rw [ShortExit.exact_cut _ _ hr hl hh,Drop.cap_length_integral,ShortExit.zero_opened,
    sub_sub_sub_cancel_left,← intervalIntegral.integral_sub (hg.intervalIntegrable 0 R)
      (hf.intervalIntegrable 0 R),← step_integral]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hr.le]
  intro x _
  dsimp only
  rw [← mul_sub,← neg_sub, single_axis_gap topologicalPsiTheory (g := g) (n := n) h x,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold axisCost
  ring

theorem axis_cost_mass {R b : ℝ} (hr : 0 < R) (hl : R ≤ 1 / 2)
    (hh : R ≤ ShortExit.bound) (hb : 0 < b) (hu : b ≤ R ^ 2 / 2) :
    D b - (C 0 - C b) = stepMass (d₀ + 1) (axisCost g n) b := by
  let s := Real.sqrt (2*b)
  have hs : 0 < s := by unfold s; positivity
  have e : s ^ 2 / 2 = b := by
    unfold s
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2*b)]
    ring
  have hu' : s ≤ R := by nlinarith only [hr,hs,e,hu]
  rw [← e]
  unfold Drop.MeasuredCut.deficit
  rw [sub_sub_sub_cancel_left]
  exact axis_cost_integral h hs (hu'.trans hl) (hu'.trans hh)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
