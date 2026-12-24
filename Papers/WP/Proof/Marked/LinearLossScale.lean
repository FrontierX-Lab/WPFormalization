import Papers.WP.Proof.Marked.SmallLossLayers
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! Numerical estimates for the NEW linear marking/order ranges: the
original small-loss sector still has a geometric ratio, and exponential
macroscopic decay is dominated by the exact loss scale for L <= c h. -/
noncomputable section
namespace WP
open Set Filter
open scoped Topology

lemma small_loss_linear_marking_cutoff (D : ℝ) (hD : 1 ≤ D) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ N G : ℕ, 2 ≤ N ∧
      ∀ g ≥ G, ∀ p : ℕ, 2 ≤ p → (p : ℝ) ≤ η * (complexity g p : ℝ) →
      ∀ c : ℕ, 2 * Real.exp 1 * D *
        ((p : ℝ) + (2 * (g / N) + (p - c) : ℕ) + 2) ≤ g := by
  let K : ℝ := Real.exp 1 * D
  have hK : 0 < K := by dsimp [K]; positivity
  let η : ℝ := min (1 / 4) (1 / (64 * K))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηq : η ≤ 1 / 4 := min_le_left _ _
  have hηK : 64 * K * η ≤ 1 := by
    have he := (le_div_iff₀ (show 0 < 64 * K by positivity)).mp
      (min_le_right (1 / 4) (1 / (64 * K)))
    nlinarith
  obtain ⟨N, hN⟩ := exists_nat_ge (16 * K + 2)
  have hN2 : 2 ≤ N := by exact_mod_cast (show (2 : ℝ) ≤ N by linarith)
  obtain ⟨G, hG⟩ := exists_nat_ge (16 * K + 4)
  refine ⟨η, hη, by linarith, N, G, hN2, ?_⟩
  intro g hg p hp hpη c
  have hgR : (G : ℝ) ≤ g := by exact_mod_cast hg
  have hgl : 16 * K + 4 ≤ (g : ℝ) := hG.trans hgR
  have hg2 : 2 ≤ g := by exact_mod_cast (show (2 : ℝ) ≤ g by linarith)
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hcomp : (complexity g p : ℝ) ≤ 4 * (g : ℝ) := by
    have he := mul_le_mul_of_nonneg_right hηq (Nat.cast_nonneg (complexity g p))
    have heq : (complexity g p : ℝ) = 2 * (g : ℝ) + p - 2 := by
      unfold complexity
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    nlinarith only [hpη, he, heq]
  have hpcut : 16 * K * (p : ℝ) ≤ g := by
    have he := mul_le_mul_of_nonneg_left
      (hpη.trans (mul_le_mul_of_nonneg_left hcomp hη.le)) (show 0 ≤ 16 * K by positivity)
    have he' := mul_le_mul_of_nonneg_right hηK hg0
    nlinarith only [he, he']
  have hfloor : ((g / N : ℕ) : ℝ) * (N : ℝ) ≤ g := by
    exact_mod_cast Nat.div_mul_le_self g N
  have hfloorcut : 16 * K * ((g / N : ℕ) : ℝ) ≤ g := by
    have he := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ (g / N : ℕ) from Nat.cast_nonneg _)
    nlinarith only [he, hfloor, show (0 : ℝ) ≤ (g / N : ℕ) from Nat.cast_nonneg _]
  have hc : ((p - c : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p c
  have hgc : 16 * K ≤ (g : ℝ) := by linarith
  have hpc' := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * K by positivity)
  rw [show 2 * Real.exp 1 * D = 2 * K by dsimp [K]; ring]
  push_cast
  nlinarith only [hpcut, hfloorcut, hgc, hpc', hg0]

namespace Analysis
/-- For a sufficiently small FIXED c, every order up to c*h retains a
loss scale greater than exp(-a*h). This does not use L^2/h smallness. -/
lemma macroscopic_exponential_le_linear_loss_scale (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ h : ℝ, 0 < h → ∀ p : ℝ, 0 ≤ p →
      ∀ L : ℕ, 1 ≤ L → (L : ℝ) ≤ c * h →
        Real.exp (-a * h) ≤ ((p + L) / h) ^ L := by
  have ht : Tendsto (fun x : ℝ => |x * Real.log x|) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul, abs_zero] using Real.continuous_mul_log.abs.tendsto (0 : ℝ)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (gt_mem_nhds ha))
  let c : ℝ := min (δ / 2) (Real.exp (-1) / 2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hce : c ≤ Real.exp (-1) := by
    have he := min_le_right (δ / 2) (Real.exp (-1) / 2)
    nlinarith [Real.exp_pos (-1)]
  have hcδ : c < δ := by
    have he := min_le_left (δ / 2) (Real.exp (-1) / 2)
    linarith
  have hclog : -a ≤ c * Real.log c := by
    have he := hsmall (show dist c 0 < δ by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos hc] using hcδ)
    linarith [neg_abs_le (c * Real.log c)]
  refine ⟨c, hc, hce.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num)), ?_⟩
  intro h hh p hp L hL hLc
  have hLR : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let t : ℝ := (L : ℝ) / h
  have ht0 : 0 < t := div_pos hLR hh
  have htc : t ≤ c := (div_le_iff₀ hh).mpr hLc
  have hlog : c * Real.log c ≤ t * Real.log t :=
    Real.mul_log_strictAntiOn.antitoneOn ⟨ht0.le, htc.trans hce⟩ ⟨hc.le, hce⟩ htc
  have he : -a * h ≤ (L : ℝ) * Real.log t := by
    have hm := mul_le_mul_of_nonneg_right (hclog.trans hlog) hh.le
    dsimp [t] at hm ⊢
    convert hm using 1
    field_simp
  calc
    _ ≤ Real.exp ((L : ℝ) * Real.log t) := Real.exp_le_exp.mpr he
    _ = t ^ L := by rw [Real.exp_nat_mul, Real.exp_log ht0]
    _ ≤ _ := by
      apply pow_le_pow_left₀ ht0.le _ L
      exact div_le_div_of_nonneg_right (by linarith) hh.le
end Analysis
end WP
