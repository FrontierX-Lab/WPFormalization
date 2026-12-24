import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeArcGraph

/-! A directed walk has projected length bounded by its scaled
graph length plus an error uniform in the number of edges. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter WP.V5.Brownian.TangentCoding
open scoped unitInterval Topology ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open Boltzmann.Width
variable {m N d : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m) (e z : C(ℝ, ℝ))
  {ε : ℝ} {s t : I}
local notation "C" => originalPlaneLabelledTreeContour hm q
local notation "L" => FiniteLabelledContour.contour (C)
local notation "G" => CyclicLabelledContour.successorGraph (L)
local notation "P" => finiteCodeProjection 1 e z
local notation "Z" => planeLabelPath hm (scale m) q
local notation "err" => dist (Z) (originalNormalizedRadialUnitPath z) + scale m

theorem suffix_bound (hc : arcControl hm q e z d ε) (h : ¬largeRepeat (L) d d)
    (γ : ℕ → PlaneTreePoint q) (hn : 3 * d < N)
    (hd : ∀ i < N, (L).Down (γ i) (γ (i + 1)))
    (hs : represents hm q s (γ (3 * d))) (ht : represents hm q t (γ N)) :
    dist ((P) s) ((P) t) ≤ scale m * N + ε := by
  have h₀ (i : ℕ) (hi : i < N) : ∃ v, γ i = some v := by
    cases hv : γ i with
    | none =>
      have hv' := hd i hi
      rw [hv] at hv'
      exact False.elim hv'
    | some v => exact ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := h₀ (3 * d) hn
  rw [hw] at hs
  change vertex hm q s = w at hs
  rw [← hs] at hw
  have he := down_height γ hd hn.le
  rw [hw] at he
  let b := (L).label (vertex hm q t) - d
  have hb : b ≤ (L).label (vertex hm q t) := by unfold b; omega
  have hl : linked (L) b (slot m s).val (slot m t).val ∧
      (L).label (vertex hm q t) ≤ (L).label (vertex hm q s) ∧
      (L).label (vertex hm q s) - (L).label (vertex hm q t) ≤ N := by
    cases hv : γ N with
    | none =>
      rw [hv] at ht he
      change (L).label (vertex hm q t) = (L).minimum at ht
      simp only [CyclicLabelledContour.pointedLabel] at he
      have hb' (j : ℕ) : b ≤ (L).label ((L).corner j) :=
        hb.trans (ht.trans_le ((L).minimum_le _))
      refine ⟨?_, ht.trans_le ((L).minimum_le _), by omega⟩
      rcases le_total (slot m s).val (slot m t).val with h' | h'
      · exact linked_direct h' (fun j _ _ => hb' j)
      exact (linked_direct h' (fun j _ _ => hb' j)).symm
    | some v =>
      rw [hv] at ht
      change vertex hm q t = v at ht
      rw [← ht] at hv
      rw [hv] at he
      simp only [CyclicLabelledContour.pointedLabel] at he
      refine ⟨linked_down h (by omega) (by omega) hn.le γ (h₀ 0 (by omega)) hd
        (slot_le_size hm q s) (slot_le_size hm q t) hw hv, by omega, by omega⟩
  have hp := linked_dist hm q e z s t b (hb.trans hl.2.1) hb hl.1
  have hv := mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ) |>.mpr hl.2.2) (scale_pos m).le
  unfold b at hp
  push_cast at hp hv
  linarith only [hv, hp, hc.2]

theorem directed_projection (hc : arcControl hm q e z d ε) (hε : 0 ≤ ε)
    (h : ¬largeRepeat (L) d d) (γ : ℕ → PlaneTreePoint q)
    (hd : ∀ i < N, (L).Down (γ i) (γ (i + 1)))
    (hs : represents hm q s (γ 0)) (ht : represents hm q t (γ N)) :
    dist ((P) s) ((P) t) ≤ scale m * N + 2 * ε := by
  have hg (i : ℕ) (hi : i ≤ N) : (G).dist (γ 0) (γ i) ≤ i :=
    graph_segment hm q γ (fun j hj => Or.inl (hd j (hj.trans_le hi)))
  rcases le_or_gt N (3 * d) with hn | hn
  · refine (arcControl.short hm q e z hc hs ht ((hg N le_rfl).trans hn)).trans ?_
    linarith only [hε, mul_nonneg (scale_pos m).le (Nat.cast_nonneg (α := ℝ) N)]
  obtain ⟨r, hr⟩ := represents_exists hm q (γ (3 * d))
  have h₁ := arcControl.short hm q e z hc hs hr (hg _ hn.le)
  have h₂ := suffix_bound hm q e z hc h γ hn hd hr ht
  linarith only [h₁, h₂, dist_triangle ((P) s) ((P) r) ((P) t)]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
