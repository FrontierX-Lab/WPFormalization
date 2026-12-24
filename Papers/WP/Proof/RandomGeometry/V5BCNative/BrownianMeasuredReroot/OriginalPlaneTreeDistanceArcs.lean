import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkMinimum
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.FiniteContourCosts
import Batteries.Tactic.OpenPrivate

/-! Uniform comparison of the literal finite graph distance to the two-arc
cost of any continuous comparison path. Both arcs use the same pair of slots. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot

theorem CyclicLabelledContour.scaled_dist_arc {V : Type*} (c : CyclicLabelledContour V)
    (i j : ℕ) (h : i ≤ j) (a b : ℝ) (ha : 0 ≤ a)
    (hb : ∀ k, i ≤ k → k ≤ j → b ≤ a * c.label (c.corner k)) :
    a * (c.successorGraph.dist (some (c.corner i)) (some (c.corner j)) : ℝ) ≤
      a * c.label (c.corner i) + a * c.label (c.corner j) - 2 * b + 2 * a := by
  obtain ⟨l, hl, he⟩ := Finset.exists_min_image (Finset.Icc i j)
    (fun k => c.label (c.corner k)) ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩
  have h₁ := c.successorGraph_dist_le_arc i j h _ (c.minimum_le (c.corner l))
    (fun k hk hk' => he k (Finset.mem_Icc.mpr ⟨hk, hk'⟩))
  have h₂ : (c.successorGraph.dist (some (c.corner i)) (some (c.corner j)) : ℝ) ≤
      (c.label (c.corner i) : ℝ) + c.label (c.corner j) - 2 * c.label (c.corner l) + 2 :=
    by exact_mod_cast h₁
  obtain ⟨hil, hlj⟩ := Finset.mem_Icc.mp hl
  linarith only [mul_le_mul_of_nonneg_left h₂ ha, hb l hil hlj]

namespace PublishedQuadrangulation.Mark

open WP.V5.Brownian.TangentCoding
open private infOn infOn_le_at from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.OriginalCodes

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)
local notation "L" => FiniteLabelledContour.contour (originalPlaneLabelledTreeContour hm q)
local notation "Z" => planeLabelPath hm (scale m) q

def slotDistance (s t : I) : ℝ :=
  scale m * (L).successorGraph.dist (some ((L).corner (slot m s).val))
    (some ((L).corner (slot m t).val))

theorem slotDistance_comm (s t : I) : slotDistance hm q s t = slotDistance hm q t s := by
  unfold slotDistance
  rw [SimpleGraph.dist_comm]

theorem slot_label_error (s : I) :
    |(Z) s - scale m * (L).label ((L).corner (slot m s).val)| ≤ scale m := by
  obtain ⟨q, f⟩ := q
  have h := mark_floor_error hm q f s
  have he := (planeLabelPath_grid hm (scale m) (q, f) _ (Nat.le_of_lt_succ
    (slot m s).isLt)).symm.trans (planeLabelPath_coeffs hm (scale m) q f (slot m s))
  rwa [← he] at h

variable (z : C(ℝ, ℝ))

local notation "err" => dist (Z) (originalNormalizedRadialUnitPath z) + scale m

theorem slot_label_comparison (s : I) :
    |scale m * (L).label ((L).corner (slot m s).val) - z s| ≤ err := by
  have ha := slot_label_error hm q s
  have hb : dist ((Z) s) (z s) ≤ dist (Z) (originalNormalizedRadialUnitPath z) :=
    ContinuousMap.dist_apply_le_dist (f := (Z)) (g := originalNormalizedRadialUnitPath z) s
  rw [Real.dist_eq, abs_le] at hb
  rw [abs_le] at ha
  exact abs_le.mpr ⟨by linarith only [ha.2, hb.1], by linarith only [ha.1, hb.2]⟩

include hm in
private theorem lift_to_slot (s t : I) (h : s ≤ t) (k : ℕ)
    (hs : (slot m s).val ≤ k) (ht : k ≤ (slot m t).val) :
    ∃ u ∈ Icc s t, (slot m u).val = k := by
  have hk := ht.trans_lt (slot m t).isLt
  obtain ⟨u, hu, he⟩ := slot_attained hm s t ⟨k, hk⟩ hs ht h
  exact ⟨u, hu, congrArg Fin.val he⟩

private theorem ordered_arcs (s t : I) (hst : s ≤ t) :
    slotDistance hm q s t ≤ circleLabelCost 1 z s t + 4 * (err) + 2 * scale m := by
  let i := (slot m s).val
  let j := (slot m t).val
  have hij : i ≤ j := slot_mono m hst
  have hs := (abs_le.mp (slot_label_comparison hm q z s)).2
  have ht := (abs_le.mp (slot_label_comparison hm q z t)).2
  rw [circleLabelCost, min_eq_left (show s.val ≤ t.val from hst),
    max_eq_right (show s.val ≤ t.val from hst)]
  let A := uIcc (s : ℝ) t
  let B := Icc 0 (s : ℝ) ∪ Icc (t : ℝ) 1
  rcases le_total (infOn z B) (infOn z A) with h | h
  · rw [max_eq_left h]
    have H := (L).scaled_dist_arc i j hij (scale m) (infOn z A - (err)) (scale_pos m).le
    have hl (k : ℕ) (hik : i ≤ k) (hkj : k ≤ j) :
        infOn z A - (err) ≤ scale m * (L).label ((L).corner k) := by
      obtain ⟨u, hu, he⟩ := lift_to_slot hm s t hst k hik hkj
      have hu' : u.val ∈ A := Icc_subset_uIcc hu
      have h₁ := infOn_le_at z z.continuous isCompact_uIcc hu'
      have h₂ := (abs_le.mp (slot_label_comparison hm q z u)).1
      rw [he] at h₂
      linarith only [h₁, h₂]
    unfold slotDistance
    dsimp only [i, j, A] at H hl
    linarith only [H hl, hs, ht]
  rw [max_eq_right h]
  have hsize : (L).size = 2 * m := originalPlaneSpatialContour_duration q
  have hj : j ≤ (L).size := hsize.symm ▸ Nat.le_of_lt_succ (slot m t).isLt
  have hw : j ≤ i + (L).size := by omega
  have H := (L).scaled_dist_arc j (i + (L).size) hw (scale m)
    (infOn z B - (err)) (scale_pos m).le
  have hl (k : ℕ) (hjk : j ≤ k) (hki : k ≤ i + (L).size) :
      infOn z B - (err) ≤ scale m * (L).label ((L).corner k) := by
    obtain ⟨u, hu, he⟩ : ∃ u : I, u.val ∈ B ∧ (L).corner (slot m u).val = (L).corner k := by
      rcases le_total k (L).size with hk | hk
      · have h₁ : (slot m 1).val = (L).size := by
          change ⌊((2 * m : ℕ) : ℝ) * 1⌋₊ = _
          rw [mul_one, Nat.floor_natCast, hsize]
        obtain ⟨u, hu, he⟩ := lift_to_slot hm t 1 t.property.2 k hjk (hk.trans_eq h₁.symm)
        exact ⟨u, Or.inr hu, congrArg (L).corner he⟩
      have h₀ : (slot m 0).val = 0 := by
        change ⌊((2 * m : ℕ) : ℝ) * 0⌋₊ = 0
        rw [mul_zero, Nat.floor_zero]
      obtain ⟨u, hu, he⟩ := lift_to_slot hm 0 s s.property.1 (k - (L).size)
        (by rw [h₀]; omega) (show k - (L).size ≤ i by omega)
      refine ⟨u, Or.inl hu, ?_⟩
      rw [he, ← (L).periodic (k - (L).size), Nat.sub_add_cancel hk]
    have h₁ := infOn_le_at z z.continuous (isCompact_Icc.union isCompact_Icc) hu
    have h₂ := (abs_le.mp (slot_label_comparison hm q z u)).1
    rw [he] at h₂
    linarith only [h₁, h₂]
  specialize H hl
  rw [(L).periodic, SimpleGraph.dist_comm] at H
  unfold slotDistance
  dsimp only [i, j, B] at H
  linarith only [H, hs, ht]

theorem slotDistance_le_circle (s t : I) :
    slotDistance hm q s t ≤ circleLabelCost 1 z s t + 4 * (err) + 2 * scale m := by
  rcases le_total s t with h | h
  · exact ordered_arcs hm q z s t h
  have hc : circleLabelCost 1 z s t = circleLabelCost 1 z t s := by
    unfold circleLabelCost
    rw [add_comm, uIcc_comm, min_comm, max_comm (s : ℝ)]
  rw [slotDistance_comm, hc]
  exact ordered_arcs hm q z t s h

end PublishedQuadrangulation.Mark

end WP.V5.Brownian.MeasuredReroot
