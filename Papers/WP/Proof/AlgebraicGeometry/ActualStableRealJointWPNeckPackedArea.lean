import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBoundedNode
import Papers.WP.Proof.Geometry.ActualOrbitBallArea

/-! A long chain of separated thick centres would exceed the quotient area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable


open OrbitSurface Metric
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ
local notation "μ₀" => OrbitSurface.area Γ

theorem distance_sample (z w : ℍ) {d : ℝ} (hd : 0 ≤ d)
    (hw : d ≤ dist (π₀ z) (π₀ w)) :
    ∃ v : ℍ, dist (π₀ z) (π₀ v) = d ∧ dist z v = d := by
  have hc : Continuous (fun u => dist (π₀ z) (π₀ u)) :=
    continuous_const.dist (analytic_projection Γ).continuous
  obtain ⟨a,ha⟩ := intermediate_value_univ z w hc
    (show d ∈ Icc (dist (π₀ z) (π₀ z)) (dist (π₀ z) (π₀ w)) from
      ⟨by simpa using hd, hw⟩)
  obtain ⟨c,hc⟩ := exists_dist_projection_eq Γ z a
  exact ⟨c • a, by rw [OrbitSurface.projection_smul]; exact ha,hc.symm.trans ha⟩

theorem disjoint_levels {X : Type} [MetricSpace X] (z : X)
    {N : ℕ} (v : Fin N → X) {r : ℝ} (hr : 0 < r)
    (hv : ∀ i, dist z (v i) = i.val * (2 * r)) :
    (Set.univ : Set (Fin N)).PairwiseDisjoint (fun i => ball (v i) r) := by
  have hh (i j : Fin N) (h : i < j) : Disjoint (ball (v i) r) (ball (v j) r) := by
    have hk : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    have hs := mul_le_mul_of_nonneg_right hk (show 0 ≤ 2 * r by positivity)
    apply Set.disjoint_left.mpr
    intro y hy hy'
    have h₀ := dist_triangle z (v i) (v j)
    rw [hv,hv] at h₀
    have h₁ := dist_triangle (v i) y (v j)
    rw [dist_comm (v i) y] at h₁
    linarith [mem_ball.mp hy,mem_ball.mp hy']
  intro i _ j _ hn
  rcases lt_or_gt_of_ne hn with hj|hj
  · exact hh i j hj
  exact (hh j i hj).symm

theorem packed_area (hf : μ₀ univ ≠ ⊤) {N : ℕ} (z : ℍ) (v : Fin N → ℍ)
    {r : ℝ} (hr : 0 < r)
    (hv : ∀ i, dist (π₀ z) (π₀ (v i)) = i.val * (2 * r))
    (hs : ∀ i, ∀ c : Γ, c ≠ 1 → 2 * r ≤ dist (v i) (c • v i)) :
    N * (2 * Real.pi * (Real.cosh r - 1)) ≤ (μ₀ univ).toReal := by
  let B (i : Fin N) := ball (π₀ (v i)) r
  have hd : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint B := by
    rw [Finset.coe_univ]
    exact disjoint_levels (π₀ z) (fun i => π₀ (v i)) hr hv
  have ht : (μ₀).real (⋃ i ∈ Finset.univ, B i) ≤ (μ₀).real univ :=
    measureReal_mono (subset_univ _) hf
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ne_top_of_subset (subset_univ _) hf)] at ht
  have he (i : Fin N) : (μ₀).real (B i) = 2 * Real.pi * (Real.cosh r - 1) := by
    have hp := Real.one_lt_cosh.mpr hr.ne'
    rw [measureReal_def,show B i = _ from rfl,area_ball_of_displacement Γ _ _ hr.le (hs i),
      ENNReal.toReal_ofReal (by positivity)]
  simpa only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using! ht


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
