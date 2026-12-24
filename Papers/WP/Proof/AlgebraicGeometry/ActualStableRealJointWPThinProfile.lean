import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinReverseArea

/-! The logarithmic coefficient on any resolved family annulus. -/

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

theorem centered_patch (p : Surface hr R) :
    ∃ E : Patch (forget hr) R, E.disk.point 0 = p.point :=
  Patch.exists_at hr (forget hr) R d₀ (atlas hr) (atlas h₁) ⟨p.point,p.ground⟩

def ratio (p : Surface hr R) : ℝ := fibreRatio μ (centered_patch R p).choose U 0

theorem ratio_at {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.disk.r)
    (ho : ∀ j, D.disk.point z ≠ R.prestable.marks j) :
    ratio μ U R (parametrization hr D.disk z) = fibreRatio μ D U z := by
  let p := parametrization hr D.disk z
  let E := (centered_patch R p).choose
  exact (ratio_equal μ D U E hz (mem_ball_self E.disk.pos)
    ((param_point hr D.disk hz).symm.trans (centered_patch R p).choose_spec.symm) ho).symm

def profile (w : ℂ) := ratio μ U R (A.value w) +
  areaLog (develop hr U R ∘ A.value) w + Real.log (Complex.normSq w)

theorem profile_at {z : ℂ} (hz : z ∈ ball (0 : ℂ) D.disk.r)
    (ho : ∀ j, D.disk.point z ≠ R.prestable.marks j)
    (hf : AnalyticAt ℂ (u) z) (hn : deriv (u) z ≠ 0)
    (he : ∀ᶠ y in 𝓝 z, A.value ((u) y) = parametrization hr D.disk y) :
    profile μ U R A ((u) z) =
      fibreRatio μ D U z + hyperbolicLog hr U D.disk z + Real.log (Complex.normSq ((u) z))
        - Real.log (Complex.normSq (deriv (u) z)) := by
  have hm : areaLog (develop hr U R ∘ A.value) ((u) z) =
      hyperbolicLog hr U D.disk z - Real.log (Complex.normSq (deriv (u) z)) := by
    exact reverse_area (uniformized_disk hr (develop hr U R) D.disk hz)
      (hyperbolic_ordinary hr U D.disk hz ho) hf hn
      (he.mono fun _ hy => congrArg (develop hr U R) hy)
  rw [profile,he.self_of_nhds,ratio_at μ U R D hz ho,hm]
  ring

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
