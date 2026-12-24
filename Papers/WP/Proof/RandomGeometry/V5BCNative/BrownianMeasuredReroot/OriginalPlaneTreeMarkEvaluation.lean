import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLabelProjection
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkInterpolation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkEnergy
import Batteries.Tactic.OpenPrivate

/-! Match arbitrary physical times with the preceding Dyck slot.
Both the head and the lifetime admit deterministic interpolation errors. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open Set OddBridge WP.V5.Brownian.BC WP.V5.Brownian.BC.OrdinaryOffspring
open scoped unitInterval
open private lineAt from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLabelPath
open private one_step from
Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMarkInterpolation

def slot (m : ℕ) (t : I) : Fin (2 * m + 1) :=
  ⟨⌊((2 * m : ℕ) : ℝ) * t.val⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le
    (mul_le_of_le_one_right (by positivity) t.property.2))⟩

theorem slot_mono (m : ℕ) : Monotone (slot m) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

variable {m : ℕ}

local notation "Slot" => Fin (2 * m + 1)
local notation "N" => ((2 * m + 1 : ℕ) : ℝ)
local notation "D" => ((2 * m : ℕ) : ℝ)

theorem slot_attained (hm : 0 < m) (s t : I) (i : Slot) (h₁ : slot m s ≤ i)
    (h₂ : i ≤ slot m t) (hst : s ≤ t) : ∃ u ∈ Icc s t, slot m u = i := by
  rcases h₁.eq_or_lt with e | e
  · exact ⟨s, ⟨le_rfl, hst⟩, e⟩
  let u := actualMarkedBridgeArityGridTime (Nat.le_of_lt_succ i.isLt)
  have hn : 0 < D := by positivity
  have he : slot m u = i := by
    apply Fin.ext
    change ⌊D * ((i.val : ℝ) / D)⌋₊ = i.val
    rw [mul_div_cancel₀ _ hn.ne', Nat.floor_natCast]
  refine ⟨u, ⟨?_, ?_⟩, he⟩
  · exact le_of_not_ge (fun h => e.not_ge (he ▸ slot_mono m h))
  · change (i.val : ℝ) / D ≤ t.val
    rw [div_le_iff₀' hn]
    exact (Nat.cast_le.mpr (Fin.le_def.mp h₂)).trans
      (Nat.floor_le (mul_nonneg hn.le t.property.1))

theorem mark_floor_error (hm : 0 < m) (q : PlaneShape m) (f : Fin m → Fin 3) (t : I) :
    |planeLabelPath hm (scale m) (q, f) t -
      scale m * ∑ r, coeffs q (slot m t) r * ((f r).val - 1 : ℝ)| ≤ scale m := by
  let T := originalPlaneSpatialTree (q, f)
  let C := (originalPlaneLabelledTreeContour hm (q, f)).contour
  let z (k : ℕ) := scale m * C.label (C.corner k)
  let k := (slot m t).val
  have ht : 0 < (originalPlaneSpatialContour T 0).length := by
    unfold T
    rw [originalPlaneSpatialContour_duration]
    omega
  have hb : |C.label (C.corner (k + 1)) - C.label (C.corner k)| ≤ 1 := by
    have h := one_step T 0 ⟨k % _, Nat.mod_lt k ht⟩
    simp only [Nat.mod_add_mod] at h
    exact h
  have hz : |z (k + 1) - z k| ≤ scale m := by
    unfold z
    rw [← mul_sub, abs_mul, abs_of_pos (scale_pos _)]
    exact mul_le_of_le_one_right (scale_pos m).le (by exact_mod_cast hb)
  have hk : k ≤ 2 * m := Nat.le_of_lt_succ (slot m t).isLt
  have he := (planeLabelPath_grid hm (scale m) (q, f) k hk).symm.trans
    (planeLabelPath_coeffs hm (scale m) q f (slot m t))
  rw [← he]
  change |lineAt z (D * t.val) - z k| ≤ _
  change |z k + (D * t.val - k) * (z (k + 1) - z k) - z k| ≤ _
  have hk' : (k : ℝ) ≤ D * t.val := Nat.floor_le (mul_nonneg (by positivity) t.property.1)
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (sub_nonneg.mpr hk')]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_iff_le_add'.mpr
    (Nat.lt_floor_add_one _).le)).trans hz

private theorem arity_gap (w : OddBridge m) (s t : I) (h : s ≤ t) :
    |actualMarkedWordArityPath w.arityWord t - actualMarkedWordArityPath w.arityWord s| ≤
      OddBridge.ratio m * (N * t.val - N * s.val) := by
  let r (u : I) (i : Slot) := actualMarkedArityRamp (N * u.val - i.val)
  have hs (i : Slot) : w.step i = ((w.arityWord i).1 : ℝ) - 1 := by
    simp [OddBridge.step, sign, actualBCMarkedOffspringStep]
  change |OddBridge.ratio m * (∑ i : Slot, r t i * (((w.arityWord i).1 : ℝ) - 1)) -
    OddBridge.ratio m * (∑ i : Slot, r s i * (((w.arityWord i).1 : ℝ) - 1))| ≤ _
  simp_rw [← hs]
  rw [← mul_sub, abs_mul, abs_of_pos (ratio_pos _), ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (ratio_pos m).le
  have hz (u : I) : ∑ i, r u i = N * u.val := actualMarkedArityRamp_sum_time _ _
  rw [← hz t, ← hz s, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum (fun i _ => ?_)
  have he : r s i ≤ r t i := min_le_min_left _ (max_le_max_left _
    (sub_le_sub_right (mul_le_mul_of_nonneg_left (show s.val ≤ t.val from h)
      (Nat.cast_nonneg _)) _))
  rw [← sub_mul, abs_mul, step_abs, mul_one, abs_of_nonneg (sub_nonneg.mpr he)]

theorem height_floor_error (q : PlaneShape m) (t : I) :
    |centeredShapePath q t - OddBridge.ratio m * planeDyckPrefixHeight q.val (slot m t).val| ≤
      3 * OddBridge.ratio m := by
  let i := slot m t
  let s := actualMarkedBridgeArityGridTime i.isLt.le
  have hn : 0 < N := by positivity
  have hN : N = D + 1 := by rw [Nat.cast_add, Nat.cast_one]
  have hs : N * s.val = i.val := mul_div_cancel₀ _ hn.ne'
  have hi : (i.val : ℝ) ≤ D * t.val := Nat.floor_le (mul_nonneg (by positivity) t.property.1)
  have hi' : D * t.val < (i.val : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht : s ≤ t := by
    change s.val ≤ t.val
    apply le_of_mul_le_mul_left _ hn
    rw [hs, hN, add_mul, one_mul]
    exact hi.trans (le_add_of_nonneg_right t.property.1)
  have h := arity_gap (completed q) s t ht
  rw [hs, show s = actualMarkedBridgeArityGridTime i.isLt.le from rfl,
    actualMarkedWordArityPath_grid (Nat.succ_pos _),
    grid_height _ _ i.isLt.le, completed_height, Int.cast_natCast] at h
  have hb : N * t.val - i.val ≤ 2 := by rw [hN]; linarith [t.property.2]
  have hc := h.trans (mul_le_mul_of_nonneg_left hb (ratio_pos m).le)
  rw [centeredShapePath_apply, add_sub_right_comm]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg t.property.1, abs_of_pos (by positivity : 0 < (Real.sqrt N)⁻¹)]
  refine (add_le_add hc (mul_le_of_le_one_left (ratio_pos m).le t.property.2)).trans ?_
  exact le_of_eq (by ring)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
