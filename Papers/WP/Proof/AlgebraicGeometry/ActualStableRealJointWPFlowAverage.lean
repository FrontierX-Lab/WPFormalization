import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowSheets

/-! Averaging smooth local affine primitives on the ordinary surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Path

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
variable {G : Type} [Group G] {D : Set ℂ}
    {δ : G → ℂ → ℂ} {p : ℂ → M} {J : G → ℂ → ℝ}

local notation "C" => 𝓘(ℝ, ℂ)
variable {ι : Type} {s : Set M} (r : SmoothPartitionOfUnity ι C M s)
    (f : ι → ℂ → ℝ) (b : ℂ → M)

def average (z : ℂ) := ∑ i ∈ r.finsupport (b z), r i (b z) * f i z

theorem smooth_average {z : ℂ} (hb : ContMDiffAt C C ∞ b z)
    (hf : ∀ i, b z ∈ tsupport (r i) → ContDiffAt ℝ ∞ (f i) z) :
    ContDiffAt ℝ ∞ (average r f b) z := by
  let I := r.fintsupport (b z)
  have ht (i : ι) (hi : i ∈ I) :
      ContDiffAt ℝ ∞ (fun y => r i (b y) * f i y) z := by
    have hr := ((r i).contMDiff _).comp z hb
    exact (contMDiffAt_iff_contDiffAt.mp hr).mul (hf i ((r.mem_fintsupport_iff _ i).mp hi))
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


theorem Sheets.cover (h : Sheets D δ p) :
    ∃ V : D → Set ℂ, (∀ i, IsOpen (V i) ∧ V i ⊆ D ∧ InjOn p (V i)) ∧
      univ ⊆ ⋃ i, p '' V i := by
  have e (z : D) : ∃ s : Set ℂ, z.val ∈ s ∧ IsOpen s ∧ s ⊆ D ∧ InjOn p s := by
    obtain ⟨d,hd,hi⟩ := h.injective z z.property
    exact ⟨D ∩ ball z.val d, ⟨z.property, mem_ball_self hd⟩,
      h.openSet.inter isOpen_ball, inter_subset_left, hi.mono inter_subset_right⟩
  choose V hV using e
  refine ⟨V, fun i => (hV i).2, ?_⟩
  intro y _
  obtain ⟨z,hz,rfl⟩ := h.onto y
  exact mem_iUnion.mpr ⟨⟨z, hz⟩, z, (hV ⟨z, hz⟩).1, rfl⟩

variable [IsManifold C ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem Sheets.scalar (h : Sheets D δ p)
    (hj : ∀ g z, z ∈ D → ContDiffAt ℝ ∞ (J g) z)
    (hc : ∀ g k z, z ∈ D → J (g * k) z = J g (δ k z) + J k z) :
    ∃ f : ℂ → ℝ, (∀ z ∈ D, ContDiffAt ℝ ∞ f z) ∧
      ∀ g z, z ∈ D → f (δ g z) = J g z + f z := by
  obtain ⟨V, hv, hv'⟩ := h.cover
  choose f hf using fun i =>
    h.local_scalar hj hc (hv i).1 (hv i).2.1 (hv i).2.2
  obtain ⟨r,hr⟩ := SmoothPartitionOfUnity.exists_isSubordinate C isClosed_univ
    (fun i => p '' V i) (fun i => h.image _ (hv i).1 (hv i).2.1) hv'
  refine ⟨average r f p, ?_, ?_⟩
  · exact fun z hz => smooth_average r f p (h.regular z hz) fun i hi =>
      (hf i z hz (hr i hi)).1
  exact fun g z hz => average_add r f p (h.proj g hz) (mem_univ _)
    fun i hi => (hf i z hz (hr i hi)).2 g

end Surface.Path
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
