import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinStrip

/-! A Schwarz estimate for an ordinary exponential annulus on any uniformized fibre. -/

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

def depth (w : ℂ) := |Real.log ‖w‖ - A.level|

def ordinaryBand (w : ℂ) :=
  ∀ t ∈ ball (0 : ℂ) (depth R A w),
    w * Complex.exp t ∈ (Ω) ∧ ∀ i, A.value (w * Complex.exp t) ≠ Surface.marked hr i

theorem disk_develop_le {Γ : SurfaceGroup}
    (J : Surface hr R ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface Γ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.r)
    {r : ℝ} (hp : 0 < r) (B : ℂ → Surface hr R)
    (ha : ∀ w ∈ ball (0 : ℂ) r, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ B w)
    (ho : ∀ w ∈ ball (0 : ℂ) r, Ordinary Γ (J (B w)))
    {t : ℂ → ℂ} (ht : DifferentiableAt ℂ t z) (ht₀ : t z = 0)
    (he : ∀ᶠ y in 𝓝 z, parametrization hr D y = B (t y)) :
    Real.exp (areaLog (J ∘ parametrization hr D) z) ≤ 8 / r ^ 2 * Complex.normSq (deriv t z) := by
  have hB : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ J := J.contMDiff.of_le (by simp)
  have hC : ∀ w ∈ ball (0 : ℂ) r, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (J ∘ B) w :=
    fun w hw => (hB _).comp w (ha w hw)
  refine factor_area (linearGroup Γ) hp (J ∘ B) hC ho
    (uniformized_disk hr J D hz) ?_ ht ht₀
  filter_upwards [he] with y hy
  exact congrArg J hy

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
