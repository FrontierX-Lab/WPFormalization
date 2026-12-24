import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinSchwarz
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinAnnular

/-! Area in the true annular coordinates with a bound on both sides of the waist. -/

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

variable (A : Band hr R)
open Cylinder
local notation "Ω" => Band.regular R A
local notation "G" => markedImage (Classical.choose (U R))
local notation "L" => develop hr U R
variable (D : Disk R.prestable.projection)
local notation "f" => A.read ∘ parametrization hr D
open Filling WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.CuspDiskFamily

theorem band_area {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r)
    (hd : DifferentiableAt ℂ (f) z) (hn : (f) z ≠ 0)
    (he : ∀ᶠ y in 𝓝 z, A.value ((f) y) = parametrization hr D y)
    (ho : ordinaryBand R A ((f) z)) (hp : 0 < depth R A ((f) z)) :
    Real.exp (hyperbolicLog hr U D z) ≤
      8 / depth R A ((f) z) ^ 2 * (Complex.normSq (deriv (f) z) / Complex.normSq ((f) z)) := by
  obtain ⟨t,ht,ht₀,he',hc⟩ := log_germ hd hn
  let P := fun w => (f) z * Complex.exp w
  have hP : ContDiff ℂ ∞ P := contDiff_const.mul Complex.contDiff_exp
  rw [← hc]
  refine disk_develop_le R D (L) hz hp (A.value ∘ P) ?_ ?_ ht ht₀ ?_
  · intro w hw
    have hA : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ A.value (P w) := interior_subset (ho w hw).1
    exact hA.comp w (hP.contMDiff w)
  · intro w hw
    apply (ordinary_iff (U R).choose).mpr
    intro i hi
    rw [← develop_mark hr U i] at hi
    exact (ho w hw).2 i ((L).injective hi)
  · filter_upwards [he,he'] with y hy hy'
    change parametrization hr D y = A.value ((f) z * Complex.exp (t y))
    rw [← hy',hy]

theorem ordinary_of_annular {x p : ℂ} {r : ℝ} (hx : x ≠ 0) (hr' : ‖x‖ < r)
    (hp : ‖p / x‖ ≤ ‖x‖)
    (hl : A.level = Real.log r)
    (ho : ∀ w, annular r p w → w ∈ (Ω) ∧ ∀ i, A.value w ≠ Surface.marked hr i) :
    ordinaryBand R A x := by
  intro t ht
  apply ho
  apply exp_annular hx hr' hp
  rwa [mem_ball_zero_iff,depth,hl] at ht

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
