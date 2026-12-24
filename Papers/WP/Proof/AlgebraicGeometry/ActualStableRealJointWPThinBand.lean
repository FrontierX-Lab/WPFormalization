import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickUniformEntropy

/-! Arbitrary genus fibre weights transported to holomorphic annuli. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

open scoped Real
open Forget.Fibre Physical.Liouville Surface WP.Geometry.Prestable
local notation "k₀" => Spec (CommRingCat.of ℂ)
open Metric WP.Geometry.ComponentStability
open scoped Manifold

namespace Thin

variable {hr} (μ : SourceMetric hr) (U : UniformizesCurves hr)
    (R : StableMarkedCurveFamily k₀ g n) [Smooth R.prestable.projection]
    (S : Forget.Fibre.System (forget hr) R) (k : Fin S.size)
local notation "Dₖ" => System.disk S k
local notation "Wₖ" => System.weight S k k
open Moving.FibreIntegral

structure Band (hr : 2 < 2 * g + n) (R : StableMarkedCurveFamily k₀ g n) where
  value : ℂ → Surface hr R
  read : Surface hr R → ℂ
  level : ℝ

variable (A : Band hr R)

def Band.regular : Set ℂ := interior {w | ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ A.value w}

def quota (w : ℂ) : ℝ := (Dₖ).cutoff (A.value w).point / S.total (A.value w).point

omit [Smooth R.prestable.projection] in
theorem quota_nonneg (w : ℂ) : 0 ≤ quota R S k A w :=
  div_nonneg ((Dₖ).cutoff_nonneg _) (S.total_pos (A.value w).ground).le

omit [Smooth R.prestable.projection] in
theorem quota_unity (w : ℂ) : ∑ j, quota R S j A w = 1 := by
  unfold quota
  rw [← Finset.sum_div]
  exact div_self (S.total_pos (A.value w).ground).ne'

theorem quota_continuous {w : ℂ} (hw : w ∈ A.regular R) :
    ContinuousAt (quota R S k A) w := by
  let _ := R.prestable.proper
  suffices ht : ∀ j, ContinuousAt (fun y => (S.disk j).cutoff (A.value y).point) w from
    (ht k).div (tendsto_finsetSum _ fun j _ => (ht j).tendsto)
      (S.total_pos (A.value w).ground).ne'
  intro j
  obtain ⟨B,hB⟩ := covered hr R (A.value w)
  let T := diskChart hr R B
  have hd : A.value w ∈ T.source := hB
  have hf : T (A.value w) ∈ ball (0 : ℂ) B.r := T.map_source hd
  have hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ A.value w := interior_subset hw
  have hh := ((B.cutoff_smooth (S.disk j) hf).continuousAt.comp
    (T.continuousAt hd)).comp hg.continuousAt
  apply hh.congr
  filter_upwards [hg.continuousAt.eventually (T.open_source.eventually_mem hd)] with y hy
  exact congrArg (S.disk j).cutoff (coordinate_spec hr B (x := A.value y) hy).2

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
