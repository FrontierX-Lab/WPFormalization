import Papers.WP.Proof.Local.GenuineCutModuli.OriginalHorocycleOrientation

/-! A lifted reversal of two positive primitive cusp shifts would reverse
the two actual horocycle depths under an oriented plane map. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.V5.Local.FN
open WP.Geometry.HyperbolicModel.Axial.ParabolicDeformation (horizontal)

private theorem periodic_decreasing_bijection (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (f : ℝ → ℝ) (hC : Continuous f) (hI : Injective f)
    (hShift : ∀ x, f (x+s) = f x-t) : StrictAnti f ∧ Surjective f := by
  have hAnti : StrictAnti f := by
    rcases hC.strictMono_of_inj hI with hM | hA
    · have he := hShift 0
      rw [zero_add] at he
      have h := hM hs
      linarith
    · exact hA
  have hPlus (k : ℕ) : f ((k : ℝ)*s) = f 0-(k : ℝ)*t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,hShift,ih]
      ring
  have hMinus (k : ℕ) : f (-((k : ℝ)*s)) = f 0+(k : ℝ)*t := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hShift (-((k.succ : ℝ)*s))
      rw [show -((k.succ : ℝ)*s)+s = -((k : ℝ)*s) by push_cast; ring,ih] at h
      push_cast at h ⊢
      linarith
  refine ⟨hAnti,fun y => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (|y-f 0|/t)
  have hk' : |y-f 0| < (k : ℝ)*t := (div_lt_iff₀ ht).mp hk
  have hy : y ∈ Icc (f ((k : ℝ)*s)) (f (-((k : ℝ)*s))) := by
    rw [hPlus,hMinus]
    have h₁ := neg_abs_le (y-f 0)
    have h₂ := le_abs_self (y-f 0)
    exact ⟨by linarith,by linarith⟩
  have hOrder : -(k : ℝ)*s ≤ (k : ℝ)*s := by
    rw [neg_mul]
    have hP : 0 ≤ (k : ℝ)*s := mul_nonneg (Nat.cast_nonneg _) hs.le
    exact (neg_nonpos.mpr hP).trans hP
  obtain ⟨x,_,he⟩ := intermediate_value_Icc' (by simpa only [neg_mul] using hOrder) hC.continuousOn hy
  exact ⟨x,he⟩

local notation "u" r:max x:max => horizontal 1 (Real.exp r) (Real.exp_pos r) x

/-- No oriented plane homeomorphism can reverse the positive angular
direction of an actual horocycle and send a point deeper on both sides. -/
theorem actual_positive_horocycle_period_not_reversed
    (P Q : SL(2, ℝ)) (G : ℍ ≃ₜ ℍ) (hG : IsotopicToIdentity G) (r r' s t : ℝ)
    (hs : 0 < s) (ht : 0 < t) (f : ℝ → ℝ) (hC : Continuous f) (hI : Injective f)
    (hAxis : ∀ x, G (P • u r x) = Q • u r' (f x))
    (z : ℍ) (hz : r < Real.log (P⁻¹ • z).im) (hz' : r' < Real.log (Q⁻¹ • G z).im) :
    ¬∀ x, f (x+s) = f x-t := by
  intro hShift
  obtain ⟨hAnti,hS⟩ := periodic_decreasing_bijection s t hs ht f hC hI hShift
  have hSign (x : ℝ) (hx : x ≠ 0) : 0 < (-1 : ℝ)*x*(f x-f 0) := by
    rw [neg_one_mul]
    rcases lt_or_gt_of_ne hx with hx | hx
    · exact mul_pos (neg_pos.mpr hx) (sub_pos.mpr (hAnti hx))
    · exact mul_pos_of_neg_of_neg (neg_neg_of_pos hx) (sub_neg.mpr (hAnti hx))
  have h := original_plane_horocycle_direction_controls_depth P Q G hG r r' (-1)
    (Or.inr rfl) f hS hSign hAxis z hz.ne'
  exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hz))
    (sub_pos.mpr hz')).not_gt h

end WP.V5.Local.MarkedReference
