import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspLimitedScale

/-! Bound every vertical derivative of a first variation by its squared Laplacian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open MeasureTheory
open scoped Real ContDiff Topology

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



theorem energy_le (hr : 0 < r) (hu : Regular a r r u)
    (hc : ∀ y ∈ ball a r, CompleteDisk r (fun z => u (y, z))) (b : E)
    {z : ℂ} (hz : z ∈ ball 0 r) (hn : z ≠ 0) (i : ℂ) :
    let v := fun w => baseDir b u (a, w)
    dir (ver E i) (baseDir b u) (a, z) ^ 2 ≤
      (i.re ^ 2 + i.im ^ 2) * (-(4 * π) * Plane.dd (fun w => v w ^ 2) z) := by
  let v := fun w => baseDir b u (a, w)
  have h : ContDiffAt ℝ ∞ (baseDir b u) (a, z) :=
    (hu.base b a (mem_closedBall_self hr.le) z (ball_subset_closedBall hz) hn).self_of_nhds
  have he : dir (ver E i) (baseDir b u) (a, z) =
      i.re * dir 1 v z + i.im * dir Complex.I v z := by
    rw [← fibre_deriv h]
    have hi : i.re • (1 : ℂ) + i.im • Complex.I = i := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    change fderiv ℝ v z i = _
    conv_lhs => rw [← hi]
    rw [map_add, map_smul, map_smul]
    rfl
  have hs := square_base_lap hr hu hc b hz hn
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
  change _ ≤ _ * (2 * (dir 1 v z ^ 2 + dir Complex.I v z ^ 2))
  have h₀ : 0 ≤ (i.re ^ 2 + i.im ^ 2) * (dir 1 v z ^ 2 + dir Complex.I v z ^ 2) := by
    positivity
  nlinarith only [h₀, sq_nonneg (i.re * dir Complex.I v z - i.im * dir 1 v z)]

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
