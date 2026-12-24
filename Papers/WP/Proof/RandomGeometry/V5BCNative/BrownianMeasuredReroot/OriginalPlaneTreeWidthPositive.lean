import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWidthSize
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWidthObstruction

/-! Positive critical mass of bounded labelled trees forcing a macroscopic
cost to cross between the two cuts. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open Visibility

private theorem split_bound (F : Finset Forest) (P : Forest → Prop) (b : ℝ)
    (h : ∀ S : Finset Forest, (∀ t ∈ S, ¬P t) → (∑ t ∈ S, treeWeight t) ≤ b)
    [DecidablePred P] :
    (∑ t ∈ F, treeWeight t) ≤ (∑ t ∈ F with P t, treeWeight t) + b := by
  have h₁ := h (F.filter (fun t => ¬ P t)) (fun _ ht => (Finset.mem_filter.mp ht).2)
  exact (Finset.sum_filter_add_sum_filter_not F P treeWeight).symm.le.trans
    (add_le_add_right h₁ _)

theorem wall_mass {K R : ℕ} {x : ℤ} (hK : 10 ^ 100 ≤ K) (hR : 0 < R)
    (hx : 16 * (K : ℤ) * R ≤ x) (hx' : x ≤ 160 * (K : ℤ) * R) :
    ∃ F : Finset Forest, (∀ t ∈ F, wall K R x t) ∧
      1 / (1000 * (height K R : ℝ) ^ 2) ≤ ∑ t ∈ F, treeWeight t := by
  classical
  let H := height K R
  let U := threshold K R
  let T := cutoff K R
  have hk : 0 < K := by omega
  have hh : 0 < H := by unfold H height; positivity
  have ht : 0 < T := by unfold T cutoff height; positivity
  have h₀ : (R : ℤ) < x := by
    have h : (1 : ℤ) ≤ K := by exact_mod_cast hk
    nlinarith
  have h₁ : 2 * x ≤ (H : ℤ) := by unfold H height; push_cast; linarith only [hx']
  obtain ⟨n, hn⟩ := rich_mass (by exact_mod_cast hR) h₀ h₁
  let F := (trees n).filter (rich H R x)
  let G := F.filter (fun t => t.numNodes ≤ T ^ 2)
  let J := G.filter (fun t => -(100 * (H : ℤ)) < floorLabel t 0)
  let S := J.filter (fun t => ¬huge R U t)
  have hf : 1 / (400 * (H : ℝ) ^ 2) ≤ ∑ t ∈ F, treeWeight t := by
    unfold F
    rw [Finset.sum_filter]
    exact hn
  have hg : (∑ t ∈ F, treeWeight t) ≤ (∑ t ∈ G, treeWeight t) +
      1 / (2000 * (H : ℝ) ^ 2) := by
    refine split_bound _ _ _ ?_
    intro E he
    refine (size_tail E ht (fun t ht => lt_of_not_ge (he t ht))).trans_eq ?_
    change 5 / ((10000 * H ^ 2 : ℕ) : ℝ) = _
    push_cast
    ring
  have hj := split_bound G (fun t => -(100 * (H : ℤ)) < floorLabel t 0) _
    (fun E he => deep_cost hh E (fun t ht => le_of_not_gt (he t ht)))
  have hs : (∑ t ∈ J, treeWeight t) ≤ (∑ t ∈ S, treeWeight t) +
      1 / (2000 * (H : ℝ) ^ 2) := by
    let P := fun t => ¬huge R U t
    have hcost := huge_small hK hR (J.filter (fun t => ¬P t)) (by
      intro t ht
      obtain ⟨hj, hp⟩ := Finset.mem_filter.mp ht
      exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2, not_not.mp hp⟩)
    exact (Finset.sum_filter_add_sum_filter_not J P treeWeight).symm.le.trans
      (add_le_add_right hcost _)
  refine ⟨S, ?_, ?_⟩
  · intro t ht
    obtain ⟨hj, hu⟩ := Finset.mem_filter.mp ht
    obtain ⟨hg, hd⟩ := Finset.mem_filter.mp hj
    obtain ⟨hf, hn⟩ := Finset.mem_filter.mp hg
    exact obstructs hk hR hx (Finset.mem_filter.mp hf).2 hn hd hu
  · change (∑ t ∈ G, treeWeight t) ≤ (∑ t ∈ J, treeWeight t) +
      1 / (2000 * (H : ℝ) ^ 2) at hj
    change 1 / (1000 * (H : ℝ) ^ 2) ≤ _
    simp only [div_eq_mul_inv, mul_inv_rev] at hf hg hj hs ⊢
    linarith only [hf, hg, hj, hs]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
