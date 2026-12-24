import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendRead

/-! Each cap identity at order j kills the corresponding original mixed coefficient. -/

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

theorem projected_gap {R : ℝ} (hr : 0 < R) (hl : R ≤ 1 / 2) (hh : R ≤ ShortExit.bound)
    {j : ℕ} (hj : j < d₁)
    (he : volumeCoeff h 0 (R ^ 2 / 2) j =
      ∑ i : Fin d₁, probeWeight (R ^ 2 / 2) j i * (C 0 - C (positiveNode (R ^ 2 / 2) i))) :
    mixedGap topologicalPsiTheory g (j :: List.replicate n 0) (d₀ - j) = 0 := by
  have ha : 0 < R ^ 2 / 2 := by positivity
  have hd : d₀ + 1 = d₁ := by unfold WP.dimension; omega
  have hz : axisCost g n j / ((j : ℝ) + 1) = 0 := by
    rw [← step_probe ha hj]
    rw [volumeCoeff,← sub_eq_zero,← Finset.sum_sub_distrib] at he
    refine Eq.trans (b := ∑ i : Fin d₁, _) ?_ he
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_sub,axis_cost_mass h hr hl hh (positiveNode_bounds ha i).1
      (positiveNode_bounds ha i).2.2,hd]
  have hf := (div_eq_zero_iff.mp hz).resolve_right (by positivity)
  exact (mul_eq_zero.mp hf).resolve_left (by
    exact neg_ne_zero.mpr (by positivity))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
