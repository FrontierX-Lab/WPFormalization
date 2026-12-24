import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspBounded

/-! Compare every parameter derivative of area to one fixed cusp. -/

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
def areaControl (w : ℂ → ℝ) (z : ℂ) := 1 + Real.exp (w z)

def logControl (w : ℂ → ℝ) (z : ℂ) := 1 + ‖-w z - 2 * Real.log ‖z‖‖

theorem area_one (w : ℂ → ℝ) (z : ℂ) :
    ‖(1 : ℂ → ℝ) z‖ ≤ ‖areaControl w z‖ := by
  rw [Pi.one_apply, norm_one, areaControl, Real.norm_eq_abs]
  exact (le_add_of_nonneg_right (Real.exp_pos _).le).trans (le_abs_self _)

theorem log_one (w : ℂ → ℝ) (z : ℂ) :
    ‖(1 : ℂ → ℝ) z‖ ≤ ‖logControl w z‖ := by
  rw [Pi.one_apply, norm_one, logControl, Real.norm_eq_abs]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (le_abs_self _)

omit [NormedSpace ℝ E] in
theorem variation_fixed (hr : 0 < r) (h : Varies a r r u) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ y ∈ U, ∀ z ∈ D r, z ≠ 0 → ‖u (y,z) - u (a,z)‖ ≤ k := by
  obtain ⟨C, hc, hv⟩ := h
  refine ⟨C * r, mul_nonneg hc hr.le, ?_⟩
  intro y hy z hz hn
  exact (hv _ hy _ (mem_ball_self hr) _ hz hn).trans
    (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le) hc)

theorem area_bound (hr : 0 < r) (hu : Regular a r r u) (h : Varies a r r u)
    (hj : ∀ n b, Jet a r r n (baseDir b u)) (n : ℕ) :
    Envelope a r (areaControl fun z => u (a, z)) n (fun p => Real.exp (u p)) := by
  induction n with
  | zero =>
    obtain ⟨k, _, hv⟩ := variation_fixed hr h
    refine ⟨⟨_, (Real.exp_pos k).le, ?_⟩, fun y hy z hz hn =>
      (hu y (ball_subset_closedBall hy) z hz hn).self_of_nhds.exp⟩
    intro y hy z hz hn
    have he := hv _ hy _ hz hn
    rw [Real.norm_eq_abs] at he
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (show Real.exp (u (a, z)) ≤ ‖areaControl (fun z => u (a,z)) z‖ by
        rw [Real.norm_eq_abs]
        exact (le_add_of_nonneg_left zero_le_one).trans (le_abs_self _)) (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp]
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans he)
  | succ n ih =>
    refine ⟨ih, fun b => ?_⟩
    have hb := ih.mul (jet_bound le_rfl (hj n b))
    rw [mul_one] at hb
    apply hb.congr
    intro y hy z hz hn
    filter_upwards [hu _ (ball_subset_closedBall hy) _ hz hn] with p hp
    have hd := (hp.differentiableAt (by simp)).hasFDerivAt.exp
    simp [baseDir, dir, hd.fderiv]

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
