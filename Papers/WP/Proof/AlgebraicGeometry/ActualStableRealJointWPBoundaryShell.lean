import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryCapSum

/-! Assemble the bounded inverse logarithms over the entire local frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

namespace Poincare

variable {d : ℕ}
local notation "E" => RealModel d

open ComplexEtale.Crossing

open Pieces.Moving.FibreIntegral SmoothCurves
local notation "J" => SmoothCurves.rotation d
local notation "c" => complexify d
variable {x : RealModel d} {f : Model d → ℂ}

variable {F : Model d → Model d} {s : Finset (Fin d)}

def slotCoordinate (s : Finset (Fin d)) (F : Model d → Model d) (j : Fin d) (z : Model d) :=
  displaced (mask s j) (F z j)

def slotCap (s : Finset (Fin d)) (F : Model d → Model d) (j : Fin d) :=
  cap ∘ logDepth (slotCoordinate s F j)

theorem slot_analytic (hf : AnalyticAt ℂ F (c x)) (j : Fin d) :
    AnalyticAt ℂ (slotCoordinate s F j) (c x) := by
  let L : Model d →L[ℂ] ℂ := ContinuousLinearMap.proj j
  exact (L.analyticAt _ |>.comp hf).add analyticAt_const

theorem slot_derivative (hf : AnalyticAt ℂ F (c x)) (j : Fin d) (u : E) :
    fderiv ℝ (slotCoordinate s F j ∘ c) x u = fderiv ℝ (F ∘ c) x u j := by
  have h : DifferentiableAt ℝ (F ∘ c) x :=
    (hf.differentiableAt.restrictScalars ℝ).comp x (complexify d).differentiableAt
  change fderiv ℝ (fun y => (F ∘ c) y j + if mask s j then 0 else 1/2) x u = _
  rw [fderiv_add_const, fderiv_apply h j]
  rfl

theorem slot_good (hf : AnalyticAt ℂ F (c x)) (j : Fin d)
    (h : slotCoordinate s F j (c x) ∈ disk) :
    ‖slotCap s F j x‖ ≤ 1 ∧ ContDiffAt ℝ ∞ (slotCap s F j) x ∧ ∀ u,
    dir u (dir u (slotCap s F j)) x + dir (J u) (dir (J u) (slotCap s F j)) x ≤
      -(rate (mask s j) (F (c x) j) (fderiv ℝ (F ∘ c) x u j)) ^ 2 := by
  have ht : 1 < logDepth (slotCoordinate s F j) x := by
    rw [logDepth_eq]
    exact depth_gt h
  have ha := slot_analytic (s := s) hf j
  refine ⟨cap_small ht,(cap_smooth ht).comp x
    (logDepth_smooth ha (Complex.normSq_pos.mp h.1)),fun u => ?_⟩
  have hh := cap_trace ha h u
  rw [slot_derivative hf] at hh
  exact hh

def shell (s : Finset (Fin d)) (F : Model d → Model d) (x : E) := ∑ j, slotCap s F j x

theorem shell_good (hf : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ F (c y) ∧
    ∀ j, slotCoordinate s F j (c y) ∈ disk) :
    ‖shell s F x‖ ≤ d ∧ ContDiffAt ℝ ∞ (shell s F) x ∧ ∀ u,
    dir u (dir u (shell s F)) x + dir (J u) (dir (J u) (shell s F)) x ≤
      -cost s (F (c x)) (fderiv ℝ (F ∘ c) x u) := by
  have hh (j) := slot_good hf.self_of_nhds.1 j (hf.self_of_nhds.2 j)
  have hs : ∀ᶠ y in 𝓝 x, ∀ j, ContDiffAt ℝ ∞ (slotCap s F j) y :=
    hf.mono fun _ hy j => (slot_good hy.1 j (hy.2 j)).2.1
  refine ⟨?_,ContDiffAt.sum (fun j _ => (hh j).2.1),fun u => ?_⟩
  · refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hh j).1)
  change dir u (dir u (fun y => ∑ j, slotCap s F j y)) x +
    dir (J u) (dir (J u) (fun y => ∑ j, slotCap s F j y)) x ≤ _
  rw [second_sum_at hs,second_sum_at hs,← Finset.sum_add_distrib,cost,← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun j _ => (hh j).2.2 u

end Poincare
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
