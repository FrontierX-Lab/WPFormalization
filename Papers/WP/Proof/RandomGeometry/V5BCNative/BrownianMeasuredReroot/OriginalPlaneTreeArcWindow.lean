import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeArcLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGridScale

/-! Failure of the uniform comparison costs a vanishing fraction of
the critical mass in the original fourth-power windows. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open Boltzmann Boltzmann.Width

open _root_.Classical in
def uncontrolled (η : ℝ) (m : ℕ) : Finset (PlaneLabelledTree m) :=
  Finset.univ.filter (fun q => ∃ hm : 0 < m, ¬controlled hm q η)

theorem uncontrolled_subset {η : ℝ} {K N m : ℕ} (hk : 0 < K)
    (hη : 2 / (K : ℝ) ≤ η) (hn : K ≤ N) (hm : m ∈ window N) :
    uncontrolled η m ⊆ repeatTrees (N / K : ℕ) (N / K : ℕ) m := by
  classical
  have hd : 1 ≤ N / K := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hn)
  have hs : scale m * (N / K : ℕ) ≤ η := by
    have hu := (Repoint.scale_window (hk.trans_le hn) hm).2
    refine le_trans ?_ hη
    rw [le_div_iff₀ (by positivity), mul_assoc]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_mul_le_self N K)
      (scale_pos m).le).trans hu
  intro q h
  obtain ⟨hm', hq⟩ := (Finset.mem_filter.mp h).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm', by
    by_contra hn'
    exact hq ⟨N / K, hd, hs, hn'⟩⟩

theorem uncontrolled_tendsto {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ 2 *
      ∑ m ∈ window N, sizeMass m * treeFrequency (uncontrolled η m)) atTop (𝓝 0) := by
  obtain ⟨K, hk⟩ := exists_nat_gt (2 / η)
  have hk' : (0 : ℝ) < K := lt_trans (by positivity) hk
  have hk'' : 0 < K := by exact_mod_cast hk'
  have h : 2 / (K : ℝ) ≤ η := (div_le_iff₀ hk').mpr
    (((div_lt_iff₀ hη).mp hk).le.trans_eq (mul_comm _ _))
  refine squeeze_zero' ?_ ?_ (repeatPrice_tendsto hk'')
  · refine Eventually.of_forall fun N => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg ?_)
    intro m _
    unfold sizeMass treeFrequency
    positivity
  filter_upwards [eventually_ge_atTop K] with N hN
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (sq_nonneg _)
  intro m hm
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card (uncontrolled_subset hk'' h hN hm)))
    (Nat.cast_nonneg _)) (by unfold sizeMass; positivity)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
