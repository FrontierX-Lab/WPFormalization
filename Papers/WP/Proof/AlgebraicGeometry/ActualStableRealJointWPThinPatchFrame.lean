import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPatchCancel

/-! The flat reference metric gives a regular logarithmic coefficient in the annulus coordinate. -/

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

theorem patch_log_frame (hμ : (forget hr).FibreFlat μ D.i (D.a 0))
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hn : deriv f 0 ≠ 0) (hz : f 0 = 0 ↔ ∃ t, D.disk.point 0 = R.prestable.marks t) :
    ∃ H : ℂ → ℝ, LogFrame H 0 ∧ ∀ᶠ z in 𝓝 (0 : ℂ),
      (∀ j, D.disk.point z ≠ R.prestable.marks j) →
      fibreRatio μ D U z + hyperbolicLog hr U D.disk z + Real.log (Complex.normSq (f z))
        - Real.log (Complex.normSq (deriv f z)) = H z := by
  have hm : LogFrame (logMetric μ D.i ∘ D.a) 0 := by
    apply hμ 0 _ (D.analytic _ (mem_closedBall_self D.disk.pos.le)) rfl
    filter_upwards [ball_mem_nhds (0 : ℂ) D.disk.pos] with z hw
    rw [D.projects z (ball_subset_closedBall hw),D.projects 0 (mem_closedBall_self D.disk.pos.le)]
    exact ⟨𝟙 _⟩
  have hd : LogFrame (fun z => Real.log (Complex.normSq (deriv f z))) 0 :=
    LogFrame.of_unit hf.deriv hn (Eventually.of_forall fun _ => rfl)
  obtain ⟨G,hG,he⟩ := patch_cancel U R D hf hn hz
  refine ⟨_,log_difference (log_difference hG hm) hd,?_⟩
  filter_upwards [he] with z hh ho
  rw [Pi.sub_apply,Pi.sub_apply,← hh ho,fibreRatio,Function.comp_apply,Function.comp_apply,
    logMetric]
  ring

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
