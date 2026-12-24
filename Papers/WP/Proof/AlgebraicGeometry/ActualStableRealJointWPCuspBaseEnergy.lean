import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspSubGreen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspDirEnergy
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSliceRegular

/-! Finite vertical Dirichlet energy of the first cusp variation. -/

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



theorem base_energy [FiniteDimensional ℝ E] (hr : 0 < r) (hu : Regular a r r u)
    (hc : ∀ y ∈ ball a r, CompleteDisk r (fun z => u (y, z))) (b : E) :
    ∃ s > 0, ∀ i : ℂ, IntegrableOn
      (fun z => (dir (ver E i) (baseDir b u) (a, z)) ^ 2) (ball (0 : ℂ) s) := by
  let f := fun w => baseDir b u (a, w) ^ 2
  obtain ⟨χ, hs, hk, hd, _, he⟩ := Drop.Slice.cutoff (ball_mem_nhds (0 : ℂ) hr)
  let w := fun z => χ z * χ z
  have ht : FibreIntegral.Test w := ⟨hd.mul hd, hk.mul_right⟩
  have hm : tsupport w ⊆ ball 0 r := by
    refine Subset.trans (closure_mono ?_) hs
    intro z hz h
    exact hz (by change χ z = 0 at h; simp [w, h])
  have hi := limited_scale hr (hu.base b) (first_variation hr hu hc b)
  have hg : Integrable (fun z => w z * Plane.dd f z) := by
    apply sub_green ht (fun z => mul_self_nonneg _) _ hi
    · intro z hz hn
      have h := square_base_lap hr hu hc b (hm hz) hn
      have hp : 0 ≤ -(4 * π) * Plane.dd f z := le_trans (by positivity) h
      exact nonpos_of_mul_nonneg_right hp (by exact neg_lt_zero.mpr (by positivity))
    intro z hz hn
    have h := hu.base b a (mem_closedBall_self hr.le) z (ball_subset_closedBall (hm hz)) hn
    have ht' : Tendsto (fun y => (a, y)) (𝓝 z) (𝓝 (a, z)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht'.eventually h] with y hy
    exact (hy.comp y (contDiffAt_const.prodMk contDiffAt_id)).pow 2
  obtain ⟨t, ht', hχ⟩ := Metric.mem_nhds_iff.mp he
  refine energy_of_mass hr hu hc b ht' (hg.integrableOn.congr_fun ?_ measurableSet_ball)
  intro z hz
  change w z * Plane.dd f z = Plane.dd f z
  simp only [w, show χ z = 1 from hχ hz, one_mul]

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
