import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathCore

/-! Base parameter after a partial traversal of the partition of unity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable
open Collision (stable_succ dimension_succ)

attribute [local instance] finiteType
local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} {hr : 2 < 2 * g + n}

variable {d l : ℕ}

def stage (x : Model d) (I : Finset (Fin l)) (q : (Model d × ℂ) × Model l) : Model d :=
  x + (∑ b ∈ I, q.2 b) • (q.1.1 - x)

variable (x : Model d) (I : Finset (Fin l)) (q : (Model d × ℂ) × Model l)

theorem stage_analytic : AnalyticAt ℂ (stage x I) q := by
  have h : AnalyticAt ℂ (fun w : (Model d × ℂ) × Model l => ∑ b ∈ I, w.2 b) q := by
    rw [show (fun w : (Model d × ℂ) × Model l => ∑ b ∈ I, w.2 b) =
        (∑ b ∈ I, fun w : (Model d × ℂ) × Model l => w.2 b) by ext; simp]
    apply Finset.analyticAt_sum
    intro b _
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin l => ℂ) b).analyticAt _
      |>.comp analyticAt_snd
  exact analyticAt_const.add (h.smul ((analyticAt_fst.comp analyticAt_fst).sub analyticAt_const))

@[simp] theorem stage_central (w : ℂ) (b : Model l) : stage x I ((x,w), b) = x := by
  simp [stage]

theorem stage_skip {i : Fin l} (hi : i ∉ I) (h : q.2 i = 0) :
    stage x (insert i I) q = stage x I q := by
  simp only [stage, Finset.sum_insert hi, h, zero_add]

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
