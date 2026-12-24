import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWidthDecode
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWidthBalls

/-! Apply the critical low-occupancy exponential estimate after exchanging
a ball center with the lowest marked point. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def family (N : ℕ) (S : ∀ m, Finset (PlaneLabelledTree m)) : Finset Forest :=
  ((Finset.range (N + 1)).sigma S).image originalEquiv

theorem family_sum (N : ℕ) (S : ∀ m, Finset (PlaneLabelledTree m)) :
    (∑ t ∈ family N S, treeWeight t) =
      ∑ m ∈ Finset.range (N + 1), ((S m).card : ℝ) * (1 / 12 ^ m) := by
  rw [family, Finset.sum_image originalEquiv.injective.injOn, Finset.sum_sigma]
  simp only [treeWeight, originalEquiv_nodes, Finset.sum_const, nsmul_eq_mul]

theorem oversized_sum {R : ℕ} (hR : 0 < R) (u N : ℕ) :
    (u : ℝ) * (∑ t ∈ family N (oversizedSet R u), treeWeight t) ≤
      ((N : ℝ) + 2) * (∑ t ∈ family N (highSet (20 * R) u), treeWeight t) := by
  rw [family_sum, family_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro m hm
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((oversized_bound hR u m).trans ?_) (by positivity)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Nat.add_le_add_right (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) 2

theorem high_sum (R u N : ℕ) : (weight (60 * R) ^ u - 1) *
    (∑ t ∈ family N (highSet (20 * R) u), treeWeight t) ≤
      4 / ((((20 : ℝ) * R) + 2) * (20 * R + 1)) := by
  let F := family N (highSet (20 * R) u)
  have he : F.filter (fun t => u ≤ occupancy t (20 * R)) = F := by
    apply Finset.filter_true_of_mem
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
  have h := occupancy_tail F (20 * R) u
  rw [he, ← mul_assoc, show 3 * 20 = 60 by rfl] at h
  push_cast at h
  exact h

def huge (R u : ℕ) (t : Forest) := oversized R u (originalEquiv.symm t).2

theorem huge_iff (R u : ℕ) (m : ℕ) (q : PlaneLabelledTree m) :
    huge R u (originalPlaneSpatialTree q) ↔ oversized R u q := by
  change oversized R u (originalEquiv.symm (originalEquiv ⟨m, q⟩)).2 ↔ _
  rw [Equiv.symm_apply_apply]

theorem huge_cost {R : ℕ} (hR : 0 < R) (u N : ℕ)
    (F : Finset Forest) (hF : ∀ t ∈ F, t.numNodes ≤ N ∧ huge R u t) :
    (weight (60 * R) ^ u - 1) * u * (∑ t ∈ F, treeWeight t) ≤
      ((N : ℝ) + 2) * (4 / ((20 * R + 2 : ℝ) * (20 * R + 1))) := by
  have hs : F ⊆ family N (oversizedSet R u) := by
    intro t ht
    obtain ⟨h₁, h₂⟩ := hF t ht
    refine Finset.mem_image.mpr ⟨originalEquiv.symm t, Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), oversizes_iff.mpr h₂⟩,
      Equiv.apply_symm_apply _ _⟩
    rwa [← originalEquiv_nodes, Equiv.apply_symm_apply]
  have hu := (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun t _ _ => (treeWeight_pos t).le)) (Nat.cast_nonneg u)).trans (oversized_sum hR u N)
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left hu
    (sub_nonneg.mpr (one_le_pow₀ (weight_ge _) (n := u)))) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (high_sum R u N) (by positivity)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
