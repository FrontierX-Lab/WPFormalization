import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinStrip

/-! Each half of a plumbing annulus and the punctured disk satisfy the same disk test. -/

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

def annular (r : ℝ) (p : ℂ) (w : ℂ) :=
  w ≠ 0 ∧ ‖w‖ < r ∧ ‖p / w‖ < r

theorem exp_small {x : ℂ} {r : ℝ} (hx : x ≠ 0) (hr : ‖x‖ < r)
    {t : ℂ} (ht : ‖t‖ < |Real.log ‖x‖ - Real.log r|) :
    ‖x * Complex.exp t‖ < r := by
  have h₁ := norm_pos_iff.mpr hx
  have h₂ := Real.log_lt_log h₁ hr
  rw [abs_of_neg (sub_neg.mpr h₂)] at ht
  rw [norm_mul,Complex.norm_exp]
  have h₃ : Real.log ‖x‖ + t.re < Real.log r := by
    linarith [Complex.re_le_norm t]
  have h₄ := Real.exp_lt_exp.mpr h₃
  rwa [Real.exp_add,Real.exp_log h₁,Real.exp_log (h₁.trans hr)] at h₄

theorem exp_annular {x p : ℂ} {r : ℝ} (hx : x ≠ 0) (hr : ‖x‖ < r)
    (hp : ‖p / x‖ ≤ ‖x‖)
    {t : ℂ} (ht : ‖t‖ < |Real.log ‖x‖ - Real.log r|) :
    annular r p (x * Complex.exp t) := by
  refine ⟨mul_ne_zero hx (Complex.exp_ne_zero t), exp_small hx hr ht,?_⟩
  rw [show p / (x * Complex.exp t) = p / x * Complex.exp (-t) by
    rw [Complex.exp_neg,div_mul_eq_div_div,div_eq_mul_inv (p / x)]]
  have h := exp_small hx hr (t := -t) (by rwa [norm_neg])
  rw [norm_mul] at h ⊢
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) h

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
