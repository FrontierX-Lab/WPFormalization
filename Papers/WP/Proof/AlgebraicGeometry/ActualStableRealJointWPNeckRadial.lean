import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTail

/-! Compact radial deformation in a disk with one missing point. -/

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

open Metric
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicThin
open WP.V5.Local.ConformalWitness.FiniteCuspCap
local notation "SL₂" => SL(2, ℝ)

theorem shrink_puncture {d : ℝ} {a : ℂ} (ha : a ∈ closedBall (0 : ℂ) d)
    {U : Set ℂ} (hu : U ∈ 𝓝 a) :
    ∃ H : unitInterval × ℂ → ℂ, Continuous H ∧ (∀ z, H (0, z) = z) ∧
      (∀ t, ∀ z ∈ closedBall (0 : ℂ) d, H (t, z) ∈ closedBall (0 : ℂ) d) ∧
      (∀ t z, z ≠ a → H (t, z) ≠ a) ∧ ∀ z ∈ closedBall (0 : ℂ) d, H (1, z) ∈ U := by
  obtain ⟨ε,he,hU⟩ := Metric.mem_nhds_iff.mp hu
  have h : Tendsto (fun r : ℝ => r * (d + d)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mul_const (d + d)
  obtain ⟨r,hr,hr',hr''⟩ := (eventually_mem_nhdsWithin.and
    ((show ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 from nhdsWithin_le_nhds
      (eventually_lt_nhds zero_lt_one)).and (h.eventually (eventually_lt_nhds he)))).exists
  change 0 < r at hr
  let b (t : unitInterval) := (1 - r) * t.val
  have hb (t : unitInterval) : 0 ≤ b t ∧ b t < 1 := by
    unfold b
    have ht := t.property
    exact ⟨mul_nonneg (by linarith) ht.1,
      (mul_le_of_le_one_right (by linarith) ht.2).trans_lt (by linarith)⟩
  let H (w : unitInterval × ℂ) := (1 - b w.1) • w.2 + b w.1 • a
  refine ⟨H, by unfold H b; fun_prop, fun z => by simp [H,b], ?_, ?_, ?_⟩
  · intro t z hz
    exact convex_closedBall (0 : ℂ) d hz ha (sub_nonneg.mpr (hb t).2.le)
      (hb t).1 (sub_add_cancel _ _)
  · intro t z hz heq
    have ht : (1 - b t) • z = (1 - b t) • a := by
      rw [show (1 - b t) • a = a - b t • a by rw [sub_smul,one_smul]]
      exact eq_sub_of_add_eq heq
    exact hz ((smul_right_injective ℂ (sub_ne_zero.mpr (hb t).2.ne')) ht)
  intro z hz
  have h₁ : H (1, z) - a = r • (z - a) := by
    change (1 - (1 - r) * 1) • z + ((1 - r) * 1) • a - a = _
    module
  apply hU
  rw [mem_ball,dist_eq_norm,h₁,norm_smul,Real.norm_of_nonneg hr.le]
  apply lt_of_le_of_lt _ hr''
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ 0).trans (add_le_add hz ha)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
