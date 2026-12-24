import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDeepSites

/-! A power strictly greater than one for the weighted counts of all
finite descending paths' endpoints, with arbitrary corner changes. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility

variable {m N : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)
local notation "T" => originalPlaneSpatialTree q
local notation "C" => FiniteLabelledContour.contour (originalPlaneLabelledTreeContour hm q)

theorem forward_deep {v : PlaneSpatialVertex (T) 0} (h : Forward (C) N v) :
    DeepEnd (shifted (C) N) (C).size 0 (C).size 0 (T) N 0 (addHeight N v.val) := by
  obtain ⟨s, t, hs, h₀, ht⟩ := h
  have hE : 2 * (T).numNodes = (C).size := by
    rw [original_size]
    exact (originalPlaneSpatialContour_duration q).symm
  have hr := (AtSite.root 0 (T) 0).label (tracks_contour hm q)
  change (C).label ((C).corner 0) = 0 at hr
  have hd := (shifted_tracks hm q N).region (N - 1)
  rw [Nat.zero_add, hE] at hd
  have he : (C).corner 0 = (C).corner (t 0) :=
    (congrArg (C).corner h₀.symm).trans (hs.1 0 (Nat.zero_le _)).2.2
  refine ⟨le_rfl, (N : ℤ) - 1, N, s, t, by omega, hd, ?_, ?_, ?_⟩
  · refine ⟨⟨hs.1, fun j hj => (shift_edge _ _ _ _).mpr (hs.2 j hj)⟩, ?_, ?_, ?_⟩
    · exact fun j hj => ⟨Nat.zero_le _, (hs.1 j hj).1, Nat.zero_le _, (hs.1 j hj).2.1⟩
    · change (C).label ((C).corner (s N)) + N = 0
      rw [hs.label le_rfl, h₀, hr]
      omega
    · change (C).label ((C).corner (s 0)) + N ≤ (N : ℤ) - 1 + 1
      rw [h₀, hr]
      omega
  · exact Or.inr ⟨rfl, AtSite.of_root hd.2.2.1 (Nat.zero_le _)
      (by rw [Nat.zero_add, hE]; exact (hs.1 0 (Nat.zero_le _)).2.1) he⟩
  have hle := (hs.1 N le_rfl).2.1
  rw [← hE] at hle
  have hc := corner_site hm q (t N) (by rw [sites_size]; omega)
  rw [ht] at hc
  unfold AtSite
  have ha := sites_add (T) 0 N
  rw [zero_add] at ha
  rw [ha]
  exact ⟨t N, by rw [List.length_map, sites_size]; omega, (Nat.zero_add _).symm,
    by rw [List.getElem_map, hc]⟩

theorem reachable_filtered {U : ℤ} {P : Forest → Prop}
    (S : Finset (PlaneSpatialVertex (T) 0))
    (h : ∀ v ∈ S, reachable hm q v N ∧ withinBand U P (T) N (addHeight N v.val)) :
    S.card ≤ tally U P (T) N 0 := by
  refine le_trans ?_ (filteredSites_card _ _ _ _ _)
  apply Finset.card_le_card_of_injOn (fun v => addHeight N v.val)
  · intro v hv
    obtain ⟨⟨γ, hγ, hd, hv⟩, hb⟩ := h v hv
    exact (forward_deep hm q (forward_down γ hγ hd hv)).filtered hb
  intro x _ y _ he
  exact Subtype.ext (addHeight_inj _ he)

theorem reachable_mass_filtered {U : ℤ} {P : Forest → Prop} (N : ℕ)
    (F : Finset (Σ m, PlaneLabelledTree m))
    (S : ∀ a : Σ m, PlaneLabelledTree m, Finset (PlaneSpatialVertex (originalForest a) 0))
    (ht : ∀ a ∈ F, ∃ ha : 0 < a.1, ∀ v ∈ S a, reachable ha a.2 v N ∧
      withinBand U P (originalForest a) N (addHeight N v.val)) :
    ∃ n, ∑ a ∈ F, treeWeight (originalForest a) * (S a).card ≤ loadAt U P n N 0 := by
  classical
  let G := F.image originalForest
  let n := G.sup BinaryTree.numNodes + 1
  have hn : G ⊆ trees n := fun t ht =>
    mem_trees (Nat.lt_succ_of_le (Finset.le_sup (f := BinaryTree.numNodes) ht))
  refine ⟨n, le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hn
    (fun t _ _ => mul_nonneg (treeWeight_pos _).le (Nat.cast_nonneg _)))⟩
  unfold G
  rw [Finset.sum_image originalForest_inj.injOn]
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨hm, hv⟩ := ht a ha
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (reachable_filtered hm _ _ hv))
    (treeWeight_pos _).le

theorem reachable_mass_steep (N : ℕ)
    (F : Finset (Σ m, PlaneLabelledTree m))
    (S : ∀ a : Σ m, PlaneLabelledTree m, Finset (PlaneSpatialVertex (originalForest a) 0))
    (ht : ∀ a ∈ F, ∃ ha : 0 < a.1, ∀ v ∈ S a, reachable ha a.2 v N) :
    ∑ a ∈ F, treeWeight (originalForest a) * (S a).card ≤ steepConstant * 2 * steep N := by
  let U : ℤ := N + (F.sup Sigma.fst : ℕ) + 1
  have hb (a : Σ m, PlaneLabelledTree m) (ha : a ∈ F) :
      (N : ℤ) + (originalForest a).numNodes < U := by
    unfold originalForest U
    rw [original_size]
    have := Finset.le_sup (f := Sigma.fst) ha
    omega
  obtain ⟨n, hn⟩ := reachable_mass_filtered (U := U) (P := fun _ => True) N F S (by
    intro a ha
    obtain ⟨hm, hv⟩ := ht a ha
    exact ⟨hm, fun v hv' => ⟨hv v hv', withinBand_all (hb _ ha)⟩⟩)
  exact hn.trans (loadAt_power (by norm_num) (restricted_total_le_two _) U n
    (Int.natCast_nonneg _) le_rfl)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
