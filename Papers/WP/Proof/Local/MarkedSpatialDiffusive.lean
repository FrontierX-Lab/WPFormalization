import Papers.WP.Proof.Local.MarkedSpatialClipping
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingFixedSize

/-! At size B^64 all paths of depth at most K B^32 have accumulated
conditional moment error of order B^18, outside a polynomial tail. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

def momentConst (r : ℕ) := ∫ z, slotMoment r z ^ (256 + 1) ∂slotLaw

theorem momentConst_nonneg (r : ℕ) : 0 ≤ momentConst r :=
  integral_nonneg fun _ => pow_nonneg ENNReal.toReal_nonneg _

def deviation (r d : ℕ) (u : ℝ) :=
  hit d fun p => u ≤ |(p.map (slotMoment r)).sum -
    d * (oneStep (slotPower (r + 1))).toReal|

private theorem exp_small (K : ℝ) :
    ∀ᶠ B : ℝ in atTop, 2 * Real.exp (-B + K) ≤ 1 / B ^ 225 := by
  have h : Tendsto (fun B : ℝ => (2 * Real.exp K) * (B ^ 225 * Real.exp (-B)))
      atTop (𝓝 0) := by
    simpa only [show (225 : ℝ) = (225 : ℕ) by norm_num,Real.rpow_natCast,
      neg_mul,one_mul,mul_zero] using (tendsto_const_nhds (x := 2 * Real.exp K)).mul
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 225 1 one_pos)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with B hh hb
  rw [le_div_iff₀ (by positivity), Real.exp_add]
  exact le_trans (le_of_eq (by ring)) hh.le

theorem moment_depth_tail (r : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ B : ℝ in atTop, ∀ d : ℕ, (d : ℝ) ≤ K * B^32 →
      originalOrdinaryMarkedWordLaw
        (deviation r d ((1 + K * momentConst r) * B^18)) ≤
        ENNReal.ofReal ((1 + K * momentConst r) / B^225) := by
  filter_upwards [exp_small K,eventually_ge_atTop 1] with B he hB
  intro d hd
  have hb : 0 < B := by linarith
  let M := momentConst r
  have hm : 0 ≤ M := momentConst_nonneg _
  have ht : (1 / B^17) * B ≤ 1 := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul]
    exact le_self_pow₀ hB (by decide)
  have h := hit_slotMoment r 256 d (B^18) (1 / B^17) B hb (by positivity) ht
  have hcut : B^18 + d * (M / B^256) ≤ (1 + K * M) * B^18 := by
    rw [add_mul,one_mul]
    apply add_le_add le_rfl
    apply (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ M / B^256)).trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    calc
      _ = K * M * B^32 := by ring
      _ ≤ K * M * B^(18+256) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by decide)) (by positivity)
      _ = _ := by rw [pow_add]; ac_rfl
  have he' : -(1 / B^17) * B^18 + d * ((1 / B^17)^2 * B^2) ≤ -B + K := by
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd
      (by positivity : 0 ≤ (1 / B^17)^2 * B^2))).trans
    exact le_of_eq (by field_simp)
  refine le_trans (measure_mono ?_) (h.trans ?_)
  · rintro w ⟨s,hs,p,hp,hl,ha⟩
    exact ⟨s,hs,p,hp,hl,hcut.trans ha⟩
  · change (d : ℝ≥0∞) * ENNReal.ofReal M / ENNReal.ofReal (B ^ (256+1)) + _ ≤ _
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    apply (add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd hm) (by positivity : 0 ≤ B ^ (256+1)))
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he')
        (by norm_num : (0:ℝ) ≤ 2)).trans he)).trans
    change _ ≤ (1 + K * M) / B^225
    exact le_of_eq (by field_simp; ring)

def badPrefix (r D : ℕ) (u : ℝ) : Set (List (ℕ × ℕ)) :=
  ⋃ d ∈ Finset.range (D + 1), deviation r d u

theorem moment_below_tail (r : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ B : ℝ in atTop, ∀ D : ℕ, (D : ℝ) ≤ K * B^32 →
      originalOrdinaryMarkedWordLaw
        (badPrefix r D ((1 + K * momentConst r) * B^18)) ≤
        ENNReal.ofReal (((K + 1) * (1 + K * momentConst r)) / B^193) := by
  filter_upwards [moment_depth_tail r K hK,eventually_ge_atTop 1] with B h hB
  intro D hD
  have hb : 0 < B := by linarith
  have hm := momentConst_nonneg r
  apply (measure_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum (fun d (hd : d ∈ Finset.range (D + 1)) => h d
    ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))).trans hD))).trans
  rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hh : ((D + 1 : ℕ) : ℝ) ≤ (K+1) * B^32 := by
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add hD (one_le_pow₀ hB)
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
