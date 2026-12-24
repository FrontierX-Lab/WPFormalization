import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspLogBarrier

/-! On a fixed punctured disk the variation of two complete metrics is bounded by the rim. -/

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

def CompleteDisk (r : ℝ) (f : ℂ → ℝ) : Prop :=
  CompleteCusp f 0 ∧ ∀ z ∈ D r, z ≠ 0 →
    ContDiffAt ℝ ∞ f z ∧ Δ f z = 4 * Real.exp (f z)

theorem CompleteDisk.compare {B : ℝ} (hf : CompleteDisk r f) (hg : CompleteDisk r g)
    (hp : 0 ≤ B) (ho : ∀ z ∈ S r, f z - g z ≤ B)
    (hx : x ∈ D r) (hn : x ≠ 0) : f x - g x ≤ B := by
  have hs (z : ℂ) (hz : z ∈ D r) (hu : z ≠ 0) :
      ContDiffAt ℝ ∞ (f - g) z := (hf.2 _ hz hu).1.sub (hg.2 _ hz hu).1
  have hc : ContinuousOn (f - g) (D r) := by
    intro z hz
    by_cases hu : z = 0
    · subst z
      exact (hf.1.continuous_sub hg.1).continuousWithinAt
    exact (hs z hz hu).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall _ _).bddAbove_image hc
  refine punctured_le hs (M := M) (fun z hz _ => hM (mem_image_of_mem _ hz)) ho ?_ hx hn
  intro z hz hu he
  obtain ⟨h, h'⟩ := hf.2 _ (ball_subset_closedBall hz) hu
  obtain ⟨k, k'⟩ := hg.2 _ (ball_subset_closedBall hz) hu
  rw [(h.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).laplacian_sub (k.of_le (by simp)), h', k'] at he
  exact (sub_nonpos.mpr (Real.exp_le_exp.mp (by linarith : Real.exp (f z) ≤ Real.exp (g z))))
    |>.trans hp

theorem CompleteDisk.variation {B : ℝ} (hf : CompleteDisk r f) (hg : CompleteDisk r g)
    (hp : 0 ≤ B) (ho : ∀ z ∈ S r, ‖f z - g z‖ ≤ B)
    (hx : x ∈ D r) : ‖f x - g x‖ ≤ B := by
  by_cases hn : x = 0
  · rwa [hn, hf.1.1, hg.1.1, sub_zero, norm_zero]
  rw [Real.norm_eq_abs, abs_le]
  have ht := hg.compare hf hp (fun z h => (le_abs_self _).trans
    (by rw [← Real.norm_eq_abs, norm_sub_rev]; exact ho z h)) hx hn
  exact ⟨by linarith, hf.compare hg hp (fun z h => (le_abs_self _).trans
    (by rw [← Real.norm_eq_abs]; exact ho z h)) hx hn⟩

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
