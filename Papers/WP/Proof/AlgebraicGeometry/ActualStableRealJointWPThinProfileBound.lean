import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinEdgeArea

/-! Uniform logarithmic reference coefficients on the two circular edges. -/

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

open Relative

variable (D : Patch (forget hr) R)
local notation "A₀" => Deligne.Adjunction.atlas R
local notation "W'" q:max => ActualRelativeCanonicalModuleFrame.originalOpen ((A₀) q)
local notation "d₀" => dimension_succ hr
attribute [local instance] finiteType
open Filling WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open scoped UpperHalfPlane MatrixGroups
variable (A : Band hr R)
local notation "u" => A.read ∘ parametrization hr D.disk

omit [Smooth R.prestable.projection] in
theorem read_at {w : ℂ} (h : disk_read R A w) {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.disk.r)
    (he : D.disk.point z = (A.value w).point) :
    (u) z = w ∧ AnalyticAt ℂ (u) z ∧ deriv (u) z ≠ 0 ∧
    ∀ᶠ y in 𝓝 z, A.value ((u) y) = parametrization hr D.disk y :=
  ⟨(congrArg A.read (Surface.ext ((param_point hr D.disk hz).trans he))).trans h.1,
    h.2 _ _ hz he⟩

theorem profile_le {z w : ℂ} (b : ℝ) (h : disk_read R A w) (hw : w ≠ 0)
    (hz : z ∈ ball (0 : ℂ) D.disk.r) (he : D.disk.point z = (A.value w).point)
    (ho : ∀ i, A.value w ≠ Surface.marked hr i) :
    profile μ U R A w ≤ b ↔
      Real.exp (fibreRatio μ D U z) * Real.exp (hyperbolicLog hr U D.disk z) ≤
      Real.exp b * (Complex.normSq (deriv (u) z) / Complex.normSq ((u) z)) := by
  obtain ⟨hew,ha,hn,hg⟩ := read_at R D A h hz he
  have h₁ := profile_at μ U R D A hz (fun i hi =>
    ho i (Surface.ext (he.symm.trans hi))) ha hn hg
  have h₂ := Complex.normSq_pos.mpr hn
  have h₃ := Complex.normSq_pos.mpr hw
  rw [hew] at h₁
  rw [h₁,← Real.exp_le_exp,Real.exp_sub,Real.exp_add,Real.exp_add,hew,
    Real.exp_log h₂,Real.exp_log h₃]
  field_simp

theorem profile_edge {r b : ℝ} {p w : ℂ} (h : tube R A r p) (hr' : 0 < r)
    (hw : w ∈ ringSet r p) (hn : w ≠ 0) (hb : ratio μ U R (A.value w) ≤ b) :
    profile μ U R A w ≤ b + Real.log 8 := by
  obtain ⟨hd,ho⟩ := tube_ring R A h hr' hw hn
  obtain ⟨E,hE⟩ := centered_patch R (A.value w)
  have h₀ : (0 : ℂ) ∈ ball (0 : ℂ) E.disk.r := mem_ball_self E.disk.pos
  obtain ⟨he,ha,_,hg⟩ := read_at R E A hd h₀ hE
  have hu := edge_area U R E A h hr' (he.symm ▸ hw) h₀ ha.differentiableAt
    (he.trans_ne hn) hg
  have hr₀ := ratio_at μ U R E h₀ (fun i hi => ho i (Surface.ext (hE.symm.trans hi)))
  rw [show parametrization hr E.disk 0 = A.value w from
    Surface.ext ((param_point hr E.disk h₀).trans hE)] at hr₀
  rw [hr₀] at hb
  rw [profile_le μ U R E A _ hd hn h₀ hE ho,Real.exp_add,Real.exp_log (by norm_num),mul_assoc]
  exact mul_le_mul (Real.exp_le_exp.mpr hb) hu (Real.exp_pos _).le (Real.exp_pos _).le

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
