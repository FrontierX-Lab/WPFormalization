import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSubdisk
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMovingUnit

/-! Keep a single analytic root on every neighbouring closed disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × ℂ → ℂ} {x : E}

open Metric

def UnitNear (f : E × ℂ → ℂ) (x : E) (R : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ z ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ f (y, z) ∧ f (y, z) ≠ 0

def RootNear (f : E × ℂ → ℂ) (x : E) (R : ℝ) : Prop :=
  ∃ (q : E → ℂ) (u : E × ℂ → ℂ), AnalyticAt ℂ q x ∧ q x = 0 ∧ UnitNear u x R ∧
    ∀ᶠ y in 𝓝 x, q y ∈ ball (0 : ℂ) R ∧
      ∀ z ∈ closedBall (0 : ℂ) R, f (y, z) = (z - q y) * u (y, z)

theorem root_near {R : ℝ} (hR : 0 < R)
    (hf : ∀ z ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ f (x, z))
    (hz : ∀ z ∈ closedBall (0 : ℂ) R, z ≠ 0 → f (x, z) ≠ 0)
    (h : ∃ (q : E → ℂ) (c : E × ℂ → ℂ), AnalyticAt ℂ q x ∧ q x = 0 ∧
      AnalyticAt ℂ c (x, 0) ∧ c (x, 0) ≠ 0 ∧
      ∀ᶠ w in 𝓝 (x, (0 : ℂ)), f w = (w.2 - q w.1) * c w ∧ c w ≠ 0) :
    RootNear f x R := by
  obtain ⟨q, c, hq, hx, hc, hn, he⟩ := h
  obtain ⟨u, hu⟩ := extend_factor hq hx hc hn he hf hz
  refine ⟨q, u, hq, hx, unit_along_compact (isCompact_closedBall _ _)
    (fun z h => (hu z h).1) (fun z h => (hu z h).2.1), ?_⟩
  have h₁ := hq.continuousAt.tendsto
  rw [hx] at h₁
  exact (h₁.eventually (isOpen_ball.eventually_mem (mem_ball_self hR))).and
    (along_compact (isCompact_closedBall 0 R) (fun w => f w = (w.2 - q w.1) * u w)
      (fun z h => (hu z h).2.2))

theorem RootNear.unique {R : ℝ} (h : RootNear f x R) :
    ∀ᶠ y in 𝓝 x, ∃! z : ℂ, z ∈ closedBall 0 R ∧ f (y, z) = 0 := by
  obtain ⟨q, u, _, _, hu, he⟩ := h
  filter_upwards [hu, he] with y hy ha
  have hm := ball_subset_closedBall ha.1
  exact ⟨q y, ⟨hm, (ha.2 _ hm).trans (by rw [sub_self, zero_mul])⟩, fun z hz =>
    sub_eq_zero.mp ((mul_eq_zero_iff_right (hy z hz.1).2).mp
      ((ha.2 z hz.1).symm.trans hz.2))⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre.Division
