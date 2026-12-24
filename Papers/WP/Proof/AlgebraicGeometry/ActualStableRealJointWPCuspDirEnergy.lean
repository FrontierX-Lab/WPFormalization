import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspDirBound

/-! Dirichlet estimates from a local Laplacian mass bound. -/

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



theorem energy_of_mass (hr : 0 < r) (hu : Regular a r r u)
    (hc : ∀ y ∈ ball a r, CompleteDisk r (fun z => u (y, z))) (b : E)
    {t : ℝ} (ht : 0 < t)
    (hi : IntegrableOn (Plane.dd (fun w => baseDir b u (a, w) ^ 2)) (ball (0 : ℂ) t)) :
    ∃ s > 0, ∀ i : ℂ, IntegrableOn
      (fun z => (dir (ver E i) (baseDir b u) (a, z)) ^ 2) (ball (0 : ℂ) s) := by
  let s := min r t / 2
  have hs := lt_min hr ht
  have hsr : s < r := (half_lt_self hs).trans_le (min_le_left _ _)
  have hst : s < t := (half_lt_self hs).trans_le (min_le_right _ _)
  have hm := hi.mono_set (closedBall_subset_ball hst)
  refine ⟨s, half_pos hs, fun i => ?_⟩
  apply IntegrableOn.mono_set _ ball_subset_closedBall
  refine ((hm.const_mul (-(4 * π))).const_mul (i.re ^ 2 + i.im ^ 2)).mono'
    (disk_measurable ?_) ?_
  · intro z hz hn
    have hd := (hu.base b a (mem_closedBall_self hr.le) z
      (closedBall_subset_closedBall hsr.le hz) hn).self_of_nhds
    have hd' : ContDiffAt ℝ ∞ (dir (ver E i) (baseDir b u)) (a, z) :=
      (hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact (hd'.continuousAt.comp (f := fun z => (a, z))
      (continuousAt_const.prodMk_nhds continuousAt_id)).pow 2
  filter_upwards [disk_ae s] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact energy_le hr hu hc b (closedBall_subset_ball hsr hz.1) hz.2 i

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
