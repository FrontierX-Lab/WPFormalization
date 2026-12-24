import Papers.WP.Proof.Local.MarkedSiblingScale
import Papers.WP.Proof.Local.MarkedSpatialFixed

/-! A polynomial error estimate uniform over all depths of order the square root. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open private exp_small from Papers.WP.Proof.Local.MarkedSpatialDiffusive

theorem sibling_below (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ B : ℝ in atTop, ∀ D : ℕ, (D : ℝ) ≤ K * B^32 →
      criticalTreeMeasure (Real.pi / 2) (actualOrdinaryRightSiblingErrorBelow D (B ^ 18)) ≤
        ENNReal.ofReal ((K + 1) / B^193) := by
  obtain ⟨C,hc,hm⟩ := sibling_exp_quadratic
  have hrate : Tendsto (fun B : ℝ => 1 / B^17) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 17 ≠ 0))
  have hneg := hrate.neg
  rw [neg_zero] at hneg
  filter_upwards [hrate.eventually hm,hneg.eventually hm,exp_small (K*C),
    eventually_ge_atTop 1] with B hp hn he hB
  intro D hd
  have hb : 0 < B := by linarith
  have hs := sibling_adaptive C hc D (B^18) (1 / B^17) (by positivity) (by
    intro v hv
    simp only [mem_insert_iff,mem_singleton_iff] at hv
    rcases hv with rfl|rfl
    · exact hp
    exact hn)
  have ht : (D:ℝ) * (C * (1 / B^17)^2) - 1 / B^17 * B^18 ≤ -B + K*C := by
    have hd' : (D:ℝ) ≤ K * B^34 :=
      hd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by decide)) hK)
    refine (sub_le_sub (mul_le_mul_of_nonneg_right hd' (by positivity)) le_rfl).trans ?_
    exact le_of_eq (by field_simp; ring)
  have hh : ((D + 1 : ℕ) : ℝ) ≤ (K+1) * B^32 := by
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add hd (one_le_pow₀ hB)
  refine hs.trans ?_
  rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul hh ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht)
    (by norm_num : (0:ℝ) ≤ 2)).trans he) (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
