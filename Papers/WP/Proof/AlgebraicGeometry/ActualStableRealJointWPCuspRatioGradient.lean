import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspLogPotential

/-! The vertical gradient square of a singular log ratio has integrable growth. -/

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


variable {q : ℂ → ℂ}


theorem potential_shift {t : ℂ → ℝ} (hc : CompleteCusp f 0)
    (hg : ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ g z)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → t z = -f z - 2 * Real.log ‖z‖ + g z)
    (b : ℂ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 →
      DifferentiableAt ℝ t z ∧ (dir b t z)^2 ≤ M * cost z := by
  have ha := scale_comparison hc
  obtain ⟨_, q, hq, hf⟩ := hc
  obtain ⟨l, hl, hs⟩ := split_potential hq
  let u := l + g
  have hu : ContDiffAt ℝ ∞ u 0 := hl.add hg.self_of_nhds
  have hb : ContinuousAt (dir b u) 0 :=
    ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).continuousAt
  have ht := hq.1.continuousAt.tendsto.norm
  rw [hq.2.1, norm_zero] at ht
  let A := (dir b u 0)^2 + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hq' : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → t z = u z + 2 * logPotential q z := by
    filter_upwards [he, hs, eventually_nhdsWithin_iff.mp hf] with z he' hs' hf' hn
    rw [he' hn, hf' hn, hs' hn]
    unfold u
    rw [Pi.add_apply]
    ring
  refine ⟨2*A + 16*‖b‖^2, by positivity, ?_⟩
  filter_upwards [hq'.eventually_nhds, hq.1.eventually_analyticAt,
    hq.1.deriv.continuousAt.eventually_ne hq.2.2, eventually_nhdsWithin_iff.mp hq.ne_zero,
    ht.eventually (gt_mem_nhds zero_lt_one), (hb.pow 2).eventually
      (gt_mem_nhds (show (dir b u 0)^2 < A from lt_add_one _)),
    eventually_nhdsWithin_iff.mp hf, ha,
    (hu.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)]
    with z he' hs' hd hn' hl' hb' hf' ha' hu' hn
  have hp := potential_diff hs' (hn' hn) hl'
  have heq : t =ᶠ[𝓝 z] (fun w => u w + 2 * logPotential q w) := by
    filter_upwards [he', eventually_ne_nhds hn] with w hw hnw
    exact hw hnw
  have hd' := hu'.differentiableAt (by simp)
  have hd'' := hp.differentiableAt (by simp)
  have hj : dir b t z = dir b u z + 2 * dir b (logPotential q) z := by
    unfold dir
    rw [heq.fderiv_eq, fderiv_fun_add hd' (hd''.const_mul _), fderiv_const_mul hd'']
    simp
  have hp' := potential_square hs' hd (hn' hn) hl' b
  rw [← hf' hn] at hp'
  have hi := hp'.trans (mul_le_mul_of_nonneg_left (ha' hn).2.1 (by positivity))
  have hB : (dir b u z)^2 ≤ A := hb'.le
  have hcost : 1 ≤ cost z := cost_ge z
  have hcost' : (radialScale z)⁻¹ ≤ cost z := le_add_of_nonneg_left zero_le_one
  refine ⟨?_, ?_⟩
  · exact (hd'.add (hd''.const_mul _)).congr_of_eventuallyEq heq
  rw [hj, add_mul]
  nlinarith only [hB, hi, sq_nonneg (dir b u z - 2 * dir b (logPotential q) z),
    mul_le_mul_of_nonneg_left hcost hA.le,
    mul_le_mul_of_nonneg_left hcost' (sq_nonneg ‖b‖)]

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
