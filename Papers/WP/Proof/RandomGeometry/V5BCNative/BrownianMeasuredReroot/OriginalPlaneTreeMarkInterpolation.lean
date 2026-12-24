import Batteries.Tactic.OpenPrivate
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLabelPath
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityGridMinimum

/-! The two fractional edges and the intervening integer segment of a label increment. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped unitInterval
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
open WP.V5.Brownian.BC.OrdinaryOffspring

open private lineAt lineAt_interval lineAt_natCast from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLabelPath

namespace Mark

private theorem line_gap {a : ℝ} (ha : 0 ≤ a) (z : ℕ → ℝ)
    (hz : ∀ i, |z (i + 1) - z i| ≤ a)
    (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) :
    |lineAt z y - lineAt z x| ≤
      |z ⌊y⌋₊ - z (min (⌊x⌋₊ + 1) ⌊y⌋₊)| + 2 * a * min 1 (y - x) := by
  let i := ⌊x⌋₊
  let j := ⌊y⌋₊
  have h₁ : (i : ℝ) ≤ x := Nat.floor_le hx
  have h₂ : x < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₃ : (j : ℝ) ≤ y := Nat.floor_le (hx.trans h)
  have h₄ : y < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hij : i ≤ j := Nat.floor_mono h
  have hm : 0 ≤ min 1 (y - x) := le_min zero_le_one (sub_nonneg.mpr h)
  have ex := lineAt_interval z i x ⟨h₁, h₂.le⟩
  have ey := lineAt_interval z j y ⟨h₃, h₄.le⟩
  change |lineAt z y - lineAt z x| ≤ |z j - z (min (i + 1) j)| + _
  rcases hij.eq_or_lt with e | e
  · rw [ex, ey, ← e, min_eq_right (Nat.le_succ i), sub_self, abs_zero, zero_add]
    rw [show z i + (y - i) * (z (i + 1) - z i) - (z i + (x - i) * (z (i + 1) - z i)) =
      (z (i + 1) - z i) * (y - x) by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr h)]
    rw [min_eq_right (by rw [← e] at h₄; linarith : y - x ≤ 1)]
    exact mul_le_mul_of_nonneg_right ((hz i).trans (by linarith)) (sub_nonneg.mpr h)
  rw [min_eq_left e]
  have h₅ : (i : ℝ) + 1 ≤ j := by exact_mod_cast e
  have hl : |z (i + 1) - lineAt z x| ≤ a * min 1 (y - x) := by
    rw [ex, show z (i + 1) - (z i + (x - i) * (z (i + 1) - z i)) =
        (z (i + 1) - z i) * ((i : ℝ) + 1 - x) by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr h₂.le)]
    exact mul_le_mul (hz i) (le_min (by linarith) (by linarith)) (by linarith) ha
  have hr : |lineAt z y - z j| ≤ a * min 1 (y - x) := by
    rw [ey, add_sub_cancel_left, abs_mul, abs_of_nonneg (sub_nonneg.mpr h₃), mul_comm]
    exact mul_le_mul (hz j) (le_min (by linarith) (by linarith)) (by linarith) ha
  have htr := abs_sub_le (lineAt z y) (z j) (lineAt z x)
  have htr' := abs_sub_le (z j) (z (i + 1)) (lineAt z x)
  linarith

private theorem one_step (t : BinaryTree (Fin 3)) (z : ℤ) (i : PlaneSpatialRank t z) :
    |(planeSpatialVertexAt t z
      ⟨(i.val + 1) % (originalPlaneSpatialContour t z).length, Nat.mod_lt _ i.isLt.bot_lt⟩).val.2 -
      (planeSpatialVertexAt t z i).val.2| ≤ 1 := by
  let j : PlaneSpatialRank t z := ⟨(i.val + 1) % (originalPlaneSpatialContour t z).length,
    Nat.mod_lt _ i.isLt.bot_lt⟩
  let d := (originalPlaneSpatialContour t z).get i
  let e := (originalPlaneSpatialContour t z).get j
  have hAddress : d.visit.target = e.visit.source := planeSpatialContour_cyclic_source t z i
  have hd := (originalPlaneSpatialContour_address_labels t z d (List.get_mem _ i)).2
  have he := (originalPlaneSpatialContour_address_labels t z e (List.get_mem _ j)).1
  rw [hAddress, he] at hd
  have hLabel : e.sourceLabel = d.targetLabel := Option.some.inj hd
  change |e.sourceLabel - d.sourceLabel| ≤ 1
  rw [hLabel]
  exact originalPlaneSpatialContour_increment_bound t z d (List.get_mem _ i)

variable {m : ℕ}

/-- The endpoints of the discrete increment depend only on the two times and the size. -/
theorem interpolation_gap (hm : 0 < m) (a : ℝ) (ha : 0 ≤ a) (s t : I) (hst : s ≤ t) :
    ∃ i j : Fin (2 * m + 1), i ≤ j ∧
      (j.val : ℝ) - i.val ≤ ((2 * m : ℕ) : ℝ) * ((t : ℝ) - s) ∧
      ∀ q : PlaneLabelledTree m,
        |planeLabelPath hm a q t - planeLabelPath hm a q s| ≤
        |planeLabelPath hm a q (actualMarkedBridgeArityGridTime (Nat.le_of_lt_succ j.isLt)) -
         planeLabelPath hm a q (actualMarkedBridgeArityGridTime (Nat.le_of_lt_succ i.isLt))| +
         2 * a * min 1 (((2 * m : ℕ) : ℝ) * ((t : ℝ) - s)) := by
  let n := 2 * m
  let x := (n : ℝ) * (s : ℝ)
  let y := (n : ℝ) * (t : ℝ)
  have hx : 0 ≤ x := mul_nonneg (by positivity) s.2.1
  have h : x ≤ y := mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _)
  have hy : y ≤ (n : ℝ) := mul_le_of_le_one_right (by positivity) t.2.2
  have hj : ⌊y⌋₊ ≤ n := Nat.floor_le_of_le hy
  let i := min (⌊x⌋₊ + 1) ⌊y⌋₊
  have hi : i ≤ ⌊y⌋₊ := min_le_right _ _
  have hlo := Nat.floor_le (hx.trans h)
  have hhi := Nat.lt_floor_add_one x
  refine ⟨⟨i, Nat.lt_succ_of_le (hi.trans hj)⟩,
    ⟨⌊y⌋₊, Nat.lt_succ_of_le hj⟩, hi, ?_, ?_⟩
  · change (⌊y⌋₊ : ℝ) - i ≤ (n : ℝ) * ((t : ℝ) - s)
    rw [mul_sub]
    change _ ≤ y - x
    unfold i
    rcases le_total (⌊x⌋₊ + 1) ⌊y⌋₊ with hmin | hmin
    · rw [min_eq_left hmin, Nat.cast_add, Nat.cast_one]
      linarith
    rw [min_eq_right hmin, sub_self]
    exact sub_nonneg.mpr h
  intro q
  let T := originalPlaneSpatialTree q
  let C := (originalPlaneLabelledTreeContour hm q).contour
  let z (k : ℕ) := a * C.label (C.corner k)
  have hz (k : ℕ) : |z (k + 1) - z k| ≤ a := by
    have ht : 0 < (originalPlaneSpatialContour T 0).length := by
      unfold T
      rw [originalPlaneSpatialContour_duration]
      omega
    have hb : |C.label (C.corner (k + 1)) - C.label (C.corner k)| ≤ 1 := by
      have hd := one_step T 0 ⟨k % _, Nat.mod_lt k ht⟩
      simp only [Nat.mod_add_mod] at hd
      exact hd
    unfold z
    rw [← mul_sub, abs_mul, abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha (by exact_mod_cast hb)
  rw [mul_sub]
  change |lineAt z y - lineAt z x| ≤
    |planeLabelPath hm a q (actualMarkedBridgeArityGridTime hj) -
     planeLabelPath hm a q (actualMarkedBridgeArityGridTime (hi.trans hj))| +
     2 * a * min 1 (y - x)
  have he (k : ℕ) (hk : k ≤ n) :
      planeLabelPath hm a q (actualMarkedBridgeArityGridTime hk) = z k :=
    planeLabelPath_grid hm a q k hk
  rw [he, he]
  exact line_gap ha z hz x y hx h

end Mark
end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
