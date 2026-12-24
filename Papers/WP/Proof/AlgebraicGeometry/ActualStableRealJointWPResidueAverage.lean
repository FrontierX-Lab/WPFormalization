import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResiduePartition

/-! Smoothness and normalization of the local trace correction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Lift

variable {G : Type} [Group G] {D : Set ℂ}
    {δ : G → ℂ → ℂ} {p : ℂ → ℂ} {J : G → ℂ → ℝ}
local notation "E" => ℂ × ℝ
local notation "C" => 𝓘(ℝ, E)
variable {ι : Type}

variable {s : Set E} (r : SmoothPartitionOfUnity ι C E s)
    (f : ι → ℂ → ℝ) (b : ℂ → E)

def average (z : ℂ) := ∑ i ∈ r.finsupport (b z), r i (b z) * f i z

theorem smooth_average {z : ℂ} (hb : ContDiffAt ℝ ∞ b z)
    (hf : ∀ i, b z ∈ tsupport (r i) → ContDiffAt ℝ ∞ (f i) z) :
    ContDiffAt ℝ ∞ (average r f b) z := by
  let I := r.fintsupport (b z)
  have ht (i : ι) (hi : i ∈ I) :
      ContDiffAt ℝ ∞ (fun y => r i (b y) * f i y) z := by
    have hr := contMDiff_iff_contDiff.mp (r i).contMDiff
    exact (hr.contDiffAt.comp z hb).mul (hf i ((r.mem_fintsupport_iff _ i).mp hi))
  apply (ContDiffAt.sum ht).congr_of_eventuallyEq
  filter_upwards [hb.continuousAt.eventually (r.eventually_finsupport_subset (b z))] with y hy
  apply Finset.sum_subset hy
  intro i _ hi
  have hn : r i (b y) = 0 := by
    by_contra h
    exact hi ((r.mem_finsupport (b y)).mpr h)
  rw [hn, zero_mul]

theorem average_add {z w : ℂ} {t : ℝ} (he : b w = b z) (hz : b z ∈ s)
    (hf : ∀ i, b z ∈ tsupport (r i) → f i w = t + f i z) :
    average r f b w = t + average r f b z := by
  unfold average
  rw [he]
  have h (i : ι) (hi : i ∈ r.finsupport (b z)) :
      r i (b z) * f i w = r i (b z) * t + r i (b z) * f i z := by
    rw [hf i ((r.mem_fintsupport_iff _ i).mp (r.finsupport_subset_fintsupport _ hi)), mul_add]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.sum_mul, r.sum_finsupport _ hz,
    one_mul]

end Lift
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
