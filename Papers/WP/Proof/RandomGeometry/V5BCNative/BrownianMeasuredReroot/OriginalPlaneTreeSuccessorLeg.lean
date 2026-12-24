import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSmallStep
import Batteries.Tactic.OpenPrivate

/-! Individual successor edges have small limiting label cost, through
a direct comparison on the corresponding arc of the time circle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter WP.V5.Brownian.TangentCoding
open scoped unitInterval Topology ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open private infOn from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.OriginalCodes

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m) (e z : C(ℝ, ℝ))
local notation "C" => originalPlaneLabelledTreeContour hm q
local notation "L" => FiniteLabelledContour.contour (C)
local notation "P" => finiteCodeProjection 1 e z
local notation "Z" => planeLabelPath hm (scale m) q
local notation "err" => dist (Z) (originalNormalizedRadialUnitPath z) + scale m

include hm in
theorem slot_exists (i : ℕ) (hi : i ≤ 2 * m) : ∃ s : I, (slot m s).val = i := by
  have h₀ : (slot m 0).val = 0 := by
    change ⌊((2 * m : ℕ) : ℝ) * 0⌋₊ = 0
    rw [mul_zero, Nat.floor_zero]
  have h₁ : (slot m 1).val = 2 * m := by
    change ⌊((2 * m : ℕ) : ℝ) * 1⌋₊ = 2 * m
    rw [mul_one, Nat.floor_natCast]
  obtain ⟨u, _, hu⟩ := slot_attained hm 0 1 ⟨i, Nat.lt_succ_of_le hi⟩
    (show (slot m 0).val ≤ i by rw [h₀]; omega) (hi.trans_eq h₁.symm) zero_le_one
  exact ⟨u, congrArg Fin.val hu⟩

def legError : ℝ := 4 * (err) + scale m

private theorem under (b : ℤ) (S : Set ℝ) (hs : S.Nonempty) (hI : S ⊆ I)
    (hs' : ∀ u : I, u.val ∈ S → b ≤ (L).label (vertex hm q u)) :
    scale m * b - (err) ≤ infOn z S := by
  refine le_csInf (hs.image z) ?_
  rintro _ ⟨x, hx, rfl⟩
  let u : I := ⟨x, hI hx⟩
  have he := (abs_le.mp (slot_label_comparison hm q z u)).2
  have ht := mul_le_mul_of_nonneg_left (Int.cast_le.mpr (hs' u hx)) (scale_pos m).le
  unfold vertex at ht
  change scale m * b - (err) ≤ z u
  linarith only [ht, he]

private theorem leg (s t : I) (b : ℤ)
    (h : (L).label (vertex hm q s) + (L).label (vertex hm q t) ≤ 2 * b + 1)
    (hmin : scale m * b - (err) ≤ max (infOn z (uIcc s.val t.val))
      (infOn z (Icc 0 (min s.val t.val) ∪ Icc (max s.val t.val) 1))) :
    dist ((P) s) ((P) t) ≤ legError hm q z := by
  have hD := codeProjection_dist_le (finiteTreeSame 1 e) (finiteCost 1 z)
    (fun _ _ => ENNReal.ofReal_ne_top) s t
  rw [finiteCost, ENNReal.toReal_ofReal (circleLabelCost_nonneg _ z z.continuous _ _)] at hD
  have h' := mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ) |>.mpr h) (scale_pos m).le
  unfold vertex at h'
  push_cast at h'
  have hs := (abs_le.mp (slot_label_comparison hm q z s)).1
  have ht := (abs_le.mp (slot_label_comparison hm q z t)).1
  unfold circleLabelCost at hD
  unfold legError
  apply hD.trans
  linarith only [hs, ht, h', hmin]

theorem minima_leg (s t : I) (hs : (L).label (vertex hm q s) = (L).minimum)
    (ht : (L).label (vertex hm q t) = (L).minimum) :
    dist ((P) s) ((P) t) ≤ legError hm q z := by
  apply leg hm q e z s t (L).minimum (by rw [hs, ht]; omega)
  apply le_max_of_le_left
  exact under hm q z _ _ ⟨s.val, left_mem_uIcc⟩
    (uIcc_subset_Icc s.property t.property) (fun _ _ => (L).minimum_le _)

private theorem slot_order {s t : I} (h : (slot m s).val < (slot m t).val) : s < t :=
  lt_of_not_ge fun hs => h.not_ge (slot_mono m hs)

theorem successor_leg {i j : ℕ} (hi : i < 2 * m)
    (hj : j < i + 2 * m) (hs : (L).IsSuccessorCorner i j) :
    ∃ s t : I, vertex hm q s = (L).corner i ∧ vertex hm q t = (L).corner j ∧
      dist ((P) s) ((P) t) ≤ legError hm q z := by
  let b := (L).label ((L).corner j)
  have hbp : b + 1 = (L).label ((L).corner i) := hs.2.1
  have hb (k : ℕ) (hik : i ≤ k) (hkj : k ≤ j) : b ≤ (L).label ((L).corner k) := by
    rcases hik.eq_or_lt with rfl | hik
    · omega
    rcases hkj.eq_or_lt with rfl | hkj
    · exact le_rfl
    have h := hs.2.2 k hik hkj
    omega
  have he (s t : I) (hs : vertex hm q s = (L).corner i) (ht : vertex hm q t = (L).corner j) :
      (L).label (vertex hm q s) + (L).label (vertex hm q t) ≤ 2 * b + 1 := by
    rw [hs, ht, ← hbp]
    change b + 1 + b ≤ _
    omega
  obtain ⟨s, hes⟩ := slot_exists hm i hi.le
  have hvs : vertex hm q s = (L).corner i := congrArg (L).corner hes
  rcases le_or_gt j (2 * m) with h | h
  · obtain ⟨t, het⟩ := slot_exists hm j h
    have hvt : vertex hm q t = (L).corner j := congrArg (L).corner het
    refine ⟨s, t, hvs, hvt, leg hm q e z s t b (he s t hvs hvt) (le_max_of_le_left ?_)⟩
    have hst : s < t := slot_order (m := m) (by rw [hes, het]; exact hs.1)
    apply under hm q z b _ ⟨s.val, left_mem_uIcc⟩ (uIcc_subset_Icc s.property t.property)
    intro u hu
    rw [uIcc_of_le (show s.val ≤ t.val from hst.le)] at hu
    exact hb _ (hes.symm.trans_le (slot_mono m (show s ≤ u from hu.1)))
      ((show (slot m u).val ≤ (slot m t).val from slot_mono m hu.2).trans_eq het)
  obtain ⟨t, het⟩ := slot_exists hm (j - 2 * m) (by omega)
  have hperiod (k : ℕ) : (L).corner (k + 2 * m) = (L).corner k := by
    rw [← show (L).size = 2 * m from originalPlaneSpatialContour_duration q]
    exact (L).periodic k
  have hvt : vertex hm q t = (L).corner j := by
    unfold vertex
    rw [het, ← hperiod (j - 2 * m), Nat.sub_add_cancel h.le]
  refine ⟨s, t, hvs, hvt, leg hm q e z s t b (he s t hvs hvt) (le_max_of_le_right ?_)⟩
  have hts : t < s := slot_order (m := m) (by rw [hes, het]; omega)
  rw [min_eq_right (show t.val ≤ s.val from hts.le), max_eq_left
    (show t.val ≤ s.val from hts.le)]
  apply under hm q z b _ ⟨t.val, Or.inl ⟨t.property.1, le_rfl⟩⟩
  · rintro u (hu | hu)
    · exact ⟨hu.1, hu.2.trans t.property.2⟩
    · exact ⟨s.property.1.trans hu.1, hu.2⟩
  intro u hu
  rcases hu with hu | hu
  · have hu' : (slot m u).val ≤ j - 2 * m :=
      (show (slot m u).val ≤ (slot m t).val from slot_mono m hu.2).trans_eq het
    unfold vertex
    rw [← hperiod (slot m u).val]
    exact hb _ (by omega) (by omega)
  have hu' := Nat.le_of_lt_succ (slot m u).isLt
  exact hb _ (hes.symm.trans_le (slot_mono m (show s ≤ u from hu.1))) (hu'.trans h.le)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
