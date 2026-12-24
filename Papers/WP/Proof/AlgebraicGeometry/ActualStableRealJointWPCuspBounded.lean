import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspEnvelope

/-! Bounded and smooth coefficient functions on the fixed closed disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s

open MeasureTheory
open scoped Real

variable {m l : ℂ → ℝ} {n : ℕ}
local notation "U" => ball a r

theorem Envelope.neg (h : Envelope a r m n u) : Envelope a r m n (-u) := by
  induction n generalizing u with
  | zero =>
    obtain ⟨A, ha, hu⟩ := h.estimate
    refine ⟨⟨A, ha, ?_⟩, fun y hy z hz hn => (h.smooth _ hy _ hz hn).neg⟩
    intro y hy z hz hn
    rw [Pi.neg_apply, norm_neg]
    exact hu _ hy _ hz hn
  | succ n ih =>
    refine ⟨ih h.previous, fun b => ?_⟩
    have he : baseDir b (-u) = -baseDir b u := by
      funext p
      simp [baseDir, dir, fderiv_neg]
    rw [he]
    exact ih (h.base b)

theorem jet_bound {t : ℝ} (hrt : r ≤ t) (h : Jet a t t n u) :
    Envelope a r 1 n u := by
  induction n generalizing u with
  | zero =>
    obtain ⟨A, ha, hu⟩ := h.limited
    refine ⟨⟨A, ha, ?_⟩, ?_⟩
    · intro y hy z hz hn
      rw [Pi.one_apply, norm_one, mul_one]
      exact hu y (ball_subset_ball hrt hy) z (closedBall_subset_closedBall hrt hz) hn
    intro y hy z hz hn
    exact (h.regular y (ball_subset_closedBall (ball_subset_ball hrt hy)) z
      (closedBall_subset_closedBall hrt hz) hn).self_of_nhds
  | succ n ih => exact ⟨ih h.previous, fun b => ih (h.base b)⟩

theorem smooth_bound [FiniteDimensional ℝ E]
    (hu : ∀ p ∈ closedBall (a, (0 : ℂ)) r, ContDiffAt ℝ ∞ u p) (n : ℕ) :
    Envelope a r 1 n u := by
  induction n generalizing u with
  | zero =>
    obtain ⟨A, ha, h⟩ := limited_smooth hu []
    refine ⟨⟨A, ha, ?_⟩, ?_⟩
    · intro y hy z hz hn
      rw [Pi.one_apply, norm_one, mul_one]
      exact h _ hy _ hz hn
    intro y hy z hz _
    apply hu
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le (mem_ball.mp hy).le (mem_closedBall.mp hz)
  | succ n ih =>
    exact ⟨ih hu, fun b => ih fun p hp => smooth_direction (hu p hp) (b, 0)⟩

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
