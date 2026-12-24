import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinRead

/-! Fixed width Schwarz test on either outside circle in a smoothing ring. -/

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
local notation "h₁" => stable_succ hr
attribute [local instance] finiteType
open Filling WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open scoped UpperHalfPlane MatrixGroups
variable (A : Band hr R)
local notation "u" => A.read ∘ parametrization hr D.disk

def tube (r : ℝ) (p : ℂ) : Prop :=
  ∀ w, annular (r * Real.exp 1) p w →
    disk_read R A w ∧ ∀ i, A.value w ≠ Surface.marked hr i

omit [Smooth R.prestable.projection] in
theorem tube_ring {r : ℝ} {p w : ℂ} (h : tube R A r p)
    (hr' : 0 < r) (hw : w ∈ ringSet r p) (hne : w ≠ 0) :
    disk_read R A w ∧ ∀ i, A.value w ≠ Surface.marked hr i := by
  have hs := edge_width hr' hw hne (mem_ball_self (by norm_num : (0 : ℝ) < 1))
  rw [Complex.exp_zero,mul_one] at hs
  exact h w hs

theorem edge_area {r : ℝ} {p z : ℂ} (h : tube R A r p) (hr' : 0 < r)
    (hw : (u) z ∈ ringSet r p) (hz : z ∈ ball (0 : ℂ) D.disk.r)
    (hd : DifferentiableAt ℂ (u) z) (hn : (u) z ≠ 0)
    (he : ∀ᶠ y in 𝓝 z, A.value ((u) y) = parametrization hr D.disk y) :
    Real.exp (hyperbolicLog hr U D.disk z) ≤
      8 * (Complex.normSq (deriv (u) z) / Complex.normSq ((u) z)) := by
  obtain ⟨t,ht,ht₀,he',hc⟩ := log_germ hd hn
  let P := fun w => (u) z * Complex.exp w
  have hP : ContDiff ℂ ∞ P := contDiff_const.mul Complex.contDiff_exp
  rw [← hc,show (8 : ℝ) = 8 / 1 ^ 2 by norm_num]
  refine disk_develop_le R D.disk (develop hr U R) hz one_pos (A.value ∘ P) ?_ ?_ ht ht₀ ?_
  · intro w hw'
    have ha := read_regular R A (h _ (edge_width hr' hw hn hw')).1
    have hA : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ A.value (P w) := interior_subset ha
    exact hA.comp w (hP.contMDiff w)
  · intro w hw'
    apply (ordinary_iff (U R).choose).mpr
    intro i hi
    rw [← develop_mark hr U i] at hi
    exact (h _ (edge_width hr' hw hn hw')).2 i ((develop hr U R).injective hi)
  · filter_upwards [he,he'] with y hy hy'
    change parametrization hr D.disk y = A.value ((u) z * Complex.exp (t y))
    rw [← hy',hy]

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
