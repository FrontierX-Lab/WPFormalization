import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspFamily

/-! Pass a uniform family bound on differences to the derivative in a base direction. -/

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


def baseDir (b : E) (u : E × ℂ → ℝ) := dir (b, (0 : ℂ)) u

theorem Regular.base (hu : Regular a s r u) (b : E) :
    Regular a s r (baseDir b u) := by
  intro y hy z hz hn
  filter_upwards [hu y hy z hz hn] with p hp
  exact (hp.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem Varies.limited (h : Varies a s r u) (hu : Regular a s r u) (b : E) :
    Limited a s r (baseDir b u) := by
  obtain ⟨C, hc, he⟩ := h
  refine ⟨C * ‖b‖, mul_nonneg hc (norm_nonneg _), ?_⟩
  intro y hy z hz hn
  let F := fun x : E => (x, z)
  have hf : HasFDerivAt F (ContinuousLinearMap.inl ℝ E ℂ) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const _ _)
  have hd := ((hu y (ball_subset_closedBall hy) z hz hn).self_of_nhds.differentiableAt
    (by simp)).hasFDerivAt.comp y hf
  have hk := hd.le_of_lip' hc ((isOpen_ball.eventually_mem hy).mono
    fun w hw => he w hw y hy z hz hn)
  exact (ContinuousLinearMap.le_opNorm _ b).trans
    (mul_le_mul_of_nonneg_right hk (norm_nonneg b))

theorem first_variation [FiniteDimensional ℝ E] (hr : 0 < r) (hu : Regular a s r u)
    (hc : ∀ y ∈ K, CompleteDisk r (fun z => u (y, z))) (b : E) :
    Limited a s r (baseDir b u) :=
  (family_varies hr hu hc).limited hu b

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
