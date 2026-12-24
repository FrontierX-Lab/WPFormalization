import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSheetLog
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSheetLift

/-! The ordinary sheet and the punctured half-disk at either marked point are connected. -/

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

open IsManifold Developing
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicBoundary
open scoped Real
local notation "πi" => (Complex.ofReal Real.pi * Complex.I)
local notation "tw" => (2 * Complex.ofReal Real.pi * Complex.I)
local notation "SL₂" => SL(2, ℝ)

def halfDisk (r : ℝ) := {z : ℂ | z ∈ ball (0 : ℂ) r ∧ 0 ≤ z.re ∧ z ≠ 0}

theorem half_disk_connected {r : ℝ} (hr : 0 < r) : IsPreconnected (halfDisk r) := by
  let u := (r/2 : ℂ)
  have hu : 0 < u.re := by simp [u,hr]
  have hr' : u ∈ ball (0 : ℂ) r := by simp [u,Complex.norm_real,abs_of_pos hr,hr]
  have ha : u ∈ halfDisk r :=
    ⟨hr',hu.le,fun h => hu.ne (by rw [h,Complex.zero_re])⟩
  suffices hs : StarConvex ℝ u (halfDisk r) from (hs.isPathConnected ha).isConnected.isPreconnected
  intro y hy a b ha' hb hab
  have h₁ := convex_ball (0 : ℂ) r hr' hy.1 ha' hb hab
  rcases ha'.eq_or_lt with h|h
  · subst a
    simp only [zero_add] at hab
    simpa [hab] using hy
  have h₂ : 0 < (a • u + b • y).re := by
    simp only [Complex.add_re,Complex.smul_re,smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hy.2.1)
  exact ⟨h₁,h₂.le,fun h => h₂.ne (by rw [h,Complex.zero_re])⟩

theorem half_sheet_connected {R : ℝ} (hr : 0 < R) : IsPreconnected (halfSheet R) := by
  let u := (R/2 : ℂ)
  have hu : 0 < u.re := by simp [u,hr]
  have hs : u.re < R := by simp [u,hr]
  suffices h : StarConvex ℝ u (halfSheet R) from
    (h.isPathConnected (strip_interior hu hs)).isConnected.isPreconnected
  intro z hz a b ha hb hab
  rw [show a = 1 - b by linarith]
  exact strip_star hz hu hs ⟨hb,by linarith⟩

theorem branch_small {R : ℝ} (hr : 0 < R) (D : ℝ) :
    ∃ r > 0, ∀ z ∈ halfDisk r, z ∈ halfSheet R ∧
      ContinuousAt branchLog z ∧ (branchLog z).re < D ∧
      Complex.exp (branchLog z) = Complex.cosh z - 1 := by
  have h : ∀ᶠ z in 𝓝 (0 : ℂ),
      z.re < R ∧ Complex.cosh z ≠ -1 ∧ ‖Complex.cosh z - 1‖ < Real.exp D := by
    have ha : Continuous (fun z : ℂ => ‖Complex.cosh z - 1‖) := by fun_prop
    exact (Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hr)).and
      ((Complex.continuous_cosh.continuousAt.eventually
        (eventually_ne_nhds (by norm_num : Complex.cosh 0 ≠ -1))).and
        (ha.continuousAt.eventually (gt_mem_nhds (by simp [Real.exp_pos]))))
  obtain ⟨r,hr',hr''⟩ := Metric.mem_nhds_iff.mp (h.and branch_unit_eventually)
  refine ⟨r,hr',fun z hz => ?_⟩
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄⟩ := hr'' hz.1
  have hs : z ∈ Complex.slitPlane := by
    rcases hz.2.1.eq_or_lt with he|he
    · right; exact fun hi => hz.2.2 (Complex.ext he.symm hi)
    exact Or.inl he
  have he : Complex.exp (branchLog z) = Complex.cosh z - 1 := by
    rw [branchLog,Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero h₄),two_mul,
      Complex.exp_add,Complex.exp_log hz.2.2,← pow_two,branch_product]
  refine ⟨⟨hz.2.1,h₁,sub_ne_zero.mp (he ▸ Complex.exp_ne_zero _),h₂⟩,?_,?_,he⟩
  · have hc : ContinuousAt branchUnit z := continuousAt_const.mul
      (((continuousAt_dslope_of_ne hz.2.2).mpr (by fun_prop)).pow 2)
    exact ((continuousAt_clog h₄).comp hc).add
      (continuousAt_const.mul (continuousAt_clog hs))
  rw [← he,Complex.norm_exp] at h₃
  exact Real.exp_lt_exp.mp h₃


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
