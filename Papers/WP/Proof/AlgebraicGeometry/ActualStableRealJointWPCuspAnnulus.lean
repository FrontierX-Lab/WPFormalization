import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspLogSquare

/-! A smooth logarithmic shell cutting out one puncture. -/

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


open MeasureTheory Boundary
open scoped Real
open Plane

variable {w : ℂ → ℝ} {z : ℂ}

def profile : ℝ → ℝ := (⟨1, 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ))

theorem profile_smooth : ContDiff ℝ ∞ profile :=
  (⟨1, 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)).contDiff

theorem profile_support : HasCompactSupport profile :=
  (⟨1, 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)).hasCompactSupport

theorem profile_range (x : ℝ) : 0 ≤ profile x ∧ profile x ≤ 1 :=
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  ⟨b.nonneg, b.le_one⟩

theorem profile_one {x : ℝ} (hx : ‖x‖ < 1) : profile =ᶠ[𝓝 x] 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hx)] with t ht
  exact b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (le_of_lt ht))

theorem profile_zero {x : ℝ} (hx : 2 < ‖x‖) : profile =ᶠ[𝓝 x] 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds hx)] with t ht
  exact b.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt ht)

def annulus (a : ℝ) (z : ℂ) := if z = 0 then 0 else profile (logSquare z / a)

theorem annulus_range (a : ℝ) (z : ℂ) : 0 ≤ annulus a z ∧ annulus a z ≤ 1 := by
  by_cases hz : z = 0
  · simp [annulus, hz]
  rw [annulus, ite_eq_right hz]
  exact profile_range _

theorem annulus_zero {a : ℝ} (ha : 0 < a) : annulus a =ᶠ[𝓝 0] 0 := by
  filter_upwards [ball_mem_nhds (0 : ℂ) (Real.exp_pos (-a-1))] with z hz'
  by_cases hz : z = 0
  · exact ite_eq_left hz
  rw [annulus, ite_eq_right hz, Pi.zero_apply]
  apply (profile_zero ?_).self_of_nhds
  have hl := (Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hz)).mpr (mem_ball_zero_iff.mp hz')
  rw [Real.norm_eq_abs, log_square, lt_abs]
  exact Or.inr (by rw [lt_neg, div_lt_iff₀ ha]; linarith)

theorem annulus_smooth {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (annulus a) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hz.symm ▸ annulus_zero ha)
  have hh := profile_smooth.contDiffAt.comp z ((log_square_smooth hz).div_const a)
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz] with w hw
  exact ite_eq_right hw

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
