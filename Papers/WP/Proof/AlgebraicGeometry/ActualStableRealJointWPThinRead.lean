import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinRing

/-! Invertible analytic readings on all fibre disks give a holomorphic annular parameter. -/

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

def disk_read (w : ℂ) :=
  A.read (A.value w) = w ∧
    ∀ (E : Disk R.prestable.projection) (z : ℂ), z ∈ ball (0 : ℂ) E.r →
      E.point z = (A.value w).point →
        AnalyticAt ℂ (A.read ∘ parametrization hr E) z ∧
        deriv (A.read ∘ parametrization hr E) z ≠ 0 ∧
        ∀ᶠ y in 𝓝 z, A.value (A.read (parametrization hr E y)) = parametrization hr E y

theorem read_regular {w : ℂ} (h : disk_read R A w) : w ∈ A.regular R := by
  let E := (centered_patch R (A.value w)).choose
  have h₀ : (0 : ℂ) ∈ ball (0 : ℂ) E.disk.r := mem_ball_self E.disk.pos
  have he : E.disk.point 0 = (A.value w).point := (centered_patch R (A.value w)).choose_spec
  let v := A.read ∘ parametrization hr E.disk
  have hv : v 0 = w := (congrArg A.read
    (Surface.ext ((param_point hr E.disk h₀).trans he))).trans h.1
  obtain ⟨ha,hn,hg⟩ := h.2 E.disk 0 h₀ he
  let l := HasStrictDerivAt.localInverse v (deriv v 0) 0 ha.hasStrictDerivAt hn
  have hl : AnalyticAt ℂ l (v 0) := ha.analyticAt_localInverse hn
  have hu : l (v 0) = 0 := (ha.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds
  have hi : ∀ᶠ y in 𝓝 (v 0), v (l y) = y := ha.hasStrictDerivAt.eventually_right_inverse hn
  have ht := hl.continuousAt.tendsto
  rw [hu] at ht
  have hh : A.value =ᶠ[𝓝 (v 0)] parametrization hr E.disk ∘ l := by
    filter_upwards [hi,ht.eventually hg] with y hy hy'
    exact (congrArg A.value hy.symm).trans hy'
  let := analytic_manifold hr R
  let T := diskChart hr R E.disk
  have hT := IsManifold.subset_maximalAtlas (I := 𝓘(ℂ))
    (n := ω) (in_atlas hr R E.disk)
  rw [← hv]
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hl.eventually_analyticAt,hh.eventuallyEq_nhds,
    ht.eventually (isOpen_ball.eventually_mem h₀)] with y hy hy' hm
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω T.symm (l y) :=
    contMDiffAt_symm_of_mem_maximalAtlas hT hm
  exact ((hc.comp y hy.contDiffAt.contMDiffAt).of_le (by simp)).congr_of_eventuallyEq hy'

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
