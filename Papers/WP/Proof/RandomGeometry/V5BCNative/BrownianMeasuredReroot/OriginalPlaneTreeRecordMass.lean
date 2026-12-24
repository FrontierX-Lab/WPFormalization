import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeForwardDown
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRecordRoute
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeAscentShift
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWindowMass

/-! The critical sum of the actual numbers of reachable endpoints has
power decay, uniformly over all finite collections of plane trees. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility

variable {m N : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)
local notation "T" => originalPlaneSpatialTree q
local notation "C" => FiniteLabelledContour.contour (originalPlaneLabelledTreeContour hm q)

theorem forward_record {v : PlaneSpatialVertex (T) 0} (h : Forward (C) N v) :
    addHeight N v.val ∈ records (T) N false := by
  obtain ⟨s, t, hs, h₀, ht⟩ := h
  have hE : 2 * (T).numNodes = (C).size := by
    rw [original_size]
    exact (originalPlaneSpatialContour_duration q).symm
  have hr := (AtSite.root 0 (T) 0).label (tracks_contour hm q)
  change (C).label ((C).corner 0) = 0 at hr
  refine slide_mem (N := N) (t := t) (shifted_tracks hm q N) ?_ h₀ hE ?_
  · refine ⟨⟨hs.1, fun j hj => (shift_edge _ _ _ _).mpr (hs.2 j hj)⟩, ?_, ?_, ?_⟩
    · exact fun j hj => ⟨Nat.zero_le _, (hs.1 j hj).1, Nat.zero_le _, (hs.1 j hj).2.1⟩
    · change (C).label ((C).corner (s N)) + N = 0
      rw [hs.label le_rfl, h₀, hr]
      omega
    · change (C).label ((C).corner (s 0)) + N ≤ (N : ℤ) - 1 + 1
      rw [h₀, hr]
      omega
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

def reachable (v : PlaneSpatialVertex (T) 0) (N : ℕ) : Prop :=
  ∃ γ : ℕ → Option (PlaneSpatialVertex (T) 0), γ 0 = some ((C).corner 0) ∧
    (∀ k < N, (C).Down (γ k) (γ (k + 1))) ∧ γ N = some v

theorem reachable_card (S : Finset (PlaneSpatialVertex (T) 0))
    (h : ∀ v ∈ S, reachable hm q v N) :
    S.card ≤ (records (T) N false).card := by
  apply Finset.card_le_card_of_injOn (fun v => addHeight N v.val)
  · intro v hv
    obtain ⟨γ, hγ, hd, hv⟩ := h v hv
    exact forward_record hm q (forward_down γ hγ hd hv)
  intro x _ y _ he
  exact Subtype.ext (addHeight_inj _ he)

theorem reachable_mass :
    ∃ M p : ℝ, 0 < M ∧ 0 < p ∧ p ≤ 1 ∧ ∀ N : ℕ,
      ∀ (F : Finset (Σ m, PlaneLabelledTree m))
        (S : ∀ a : Σ m, PlaneLabelledTree m, Finset (PlaneSpatialVertex (originalForest a) 0)),
        (∀ a ∈ F, ∃ ha : 0 < a.1, ∀ v ∈ S a, reachable ha a.2 v N) →
        ∑ a ∈ F, treeWeight (originalForest a) * (S a).card ≤ M * spineFactor p N := by
  classical
  obtain ⟨M, p, hm, hp, hp', h⟩ := record_mass
  refine ⟨M, p, hm, hp, hp', ?_⟩
  intro N F S ht
  have hb := h N (by omega) (F.image originalForest)
  rw [Finset.sum_image originalForest_inj.injOn] at hb
  refine le_trans (Finset.sum_le_sum ?_) hb
  intro a ha
  obtain ⟨hm, hv⟩ := ht a ha
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (reachable_card hm _ _ hv))
    (treeWeight_pos _).le

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
