import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProductCoordinate

/-! Transverse analytic disks with a smooth extension to the whole plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}


namespace Transverse

variable {f : Model e → Model d} {r : Model e → ℂ} {z : Model e}

theorem shrink_disk {s : Set ℂ} (hs : s ∈ 𝓝 0) :
    ∃ a : ℂ → ℂ, ContDiff ℝ ∞ a ∧ (a =ᶠ[𝓝 (0 : ℂ)] id) ∧ ∀ z, a z ∈ s := by
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp hs
  let b : ContDiffBump (0 : ℂ) := ⟨R / 2,R,half_pos hR,half_lt_self hR⟩
  refine ⟨fun z => b z • z,b.contDiff.smul contDiff_id,?_,?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) b.rIn_pos] with z hz
    rw [b.one_of_mem_closedBall hz,one_smul,id]
  intro z
  apply hb
  change b z • z ∈ Metric.ball (0 : ℂ) R
  by_cases hx : dist z 0 < R
  · rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg b.nonneg]
    rw [dist_zero_right] at hx
    exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans_lt hx
  · rw [b.zero_of_le_dist (le_of_not_gt hx),zero_smul]
    exact Metric.mem_ball_self hR

theorem extend_disk {g : ℂ → Model e} (hg : AnalyticAt ℂ g 0)
    {s : Set (Model e)} (hs : s ∈ 𝓝 (g 0)) :
    ∃ a : ℂ → Model e, ContDiff ℝ ∞ a ∧ (a =ᶠ[𝓝 (0 : ℂ)] g) ∧ ∀ z, a z ∈ s := by
  have ho := hg.eventually_analyticAt
  obtain ⟨b,hb,hi,hm⟩ := shrink_disk (Filter.inter_mem ho (hg.continuousAt hs))
  refine ⟨g ∘ b,?_,hi.fun_comp g,fun z => (hm z).2⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  exact ((hm y).1.contDiffAt.restrict_scalars ℝ).comp y hb.contDiffAt

end Transverse

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
