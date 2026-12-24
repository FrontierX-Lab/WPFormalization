import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinProfile

/-! Flatness propagates to the physical coordinate, including a removable marked centre. -/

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

def removable (F : ℂ → ℝ) (z : ℂ) : Prop :=
  ∃ H : ℂ → ℝ, LogFrame H z ∧ ∀ᶠ w in 𝓝 z, w ≠ 0 → F w = H w

theorem reverse_frame {F H : ℂ → ℝ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hn : deriv f 0 ≠ 0) (hh : LogFrame H 0)
    (he : ∀ᶠ y in 𝓝 (0 : ℂ), f y ≠ 0 → F (f y) = H y) :
    removable F (f 0) := by
  let g := HasStrictDerivAt.localInverse f (deriv f 0) 0 hf.hasStrictDerivAt hn
  have hg : AnalyticAt ℂ g (f 0) := hf.analyticAt_localInverse hn
  have he' : g (f 0) = 0 := (hf.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds
  have hi : ∀ᶠ w in 𝓝 (f 0), f (g w) = w := hf.hasStrictDerivAt.eventually_right_inverse hn
  have ht := hg.continuousAt.tendsto
  rw [he'] at ht
  obtain ⟨v,hv,hm⟩ := hh
  refine ⟨H ∘ g, ⟨v ∘ g,hv.comp_of_eq hg he',ht.eventually hm⟩,?_⟩
  filter_upwards [ht.eventually he,hi] with w hw hw'
  rwa [hw'] at hw

theorem profile_frame (hμ : (forget hr).FibreFlat μ D.i (D.a 0))
    (hf : AnalyticAt ℂ (u) 0) (hn : deriv (u) 0 ≠ 0)
    (he : ∀ᶠ y in 𝓝 (0 : ℂ), A.value ((u) y) = parametrization hr D.disk y)
    (hz : (u) 0 = 0 ↔ ∃ t, D.disk.point 0 = R.prestable.marks t) :
    removable (profile μ U R A) ((u) 0) := by
  obtain ⟨H,hH,hh⟩ := patch_log_frame μ U R D hμ hf hn hz
  refine reverse_frame hf hn hH ?_
  filter_upwards [hh,he.eventually_nhds,hf.eventually_analyticAt,
    hf.deriv.continuousAt.eventually_ne hn,ball_mem_nhds (0 : ℂ) D.disk.pos] with
      z h h' ha hb hc hd
  have ho (j) : D.disk.point z ≠ R.prestable.marks j := by
    intro hj
    have he₀ := D.isolated z (ball_subset_closedBall hc) j hj
    subst z
    exact hd (hz.mpr ⟨j,hj⟩)
  exact (profile_at μ U R D A hc ho ha hb h').trans (h ho)

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
