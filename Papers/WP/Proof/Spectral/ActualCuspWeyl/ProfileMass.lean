import Papers.WP.Proof.Spectral.ActualCuspWeyl.Profile
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Exact logarithmic mass and separated supports of the radial Weyl packets. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Function Filter Set
open scoped ContDiff ENNReal Topology

namespace WP.Analysis

private theorem map_volume_logProfile_rescale (c L : ℝ) (hL : 0 < L) :
    Measure.map (fun t : ℝ => (t - c) / L) volume = ENNReal.ofReal L • (volume : Measure ℝ) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-c)).map_eq
  rw [show (fun t : ℝ => (t - c) / L) =
      (fun t : ℝ => t * L⁻¹) ∘ (fun t : ℝ => t + (-c)) from
        funext fun t => by simp only [Function.comp_apply, sub_eq_add_neg, div_eq_mul_inv]]
  have hA : Measurable (fun t : ℝ => t + (-c)) := measurable_id.add_const _
  have hM : Measurable (fun t : ℝ => t * L⁻¹) := measurable_id.mul_const _
  rw [← Measure.map_map hM hA, h, Real.map_volume_mul_right (inv_ne_zero hL.ne'), inv_inv, abs_of_pos hL]

/-- On the exact log-height line a translated, freely dilated Weyl
envelope retains its mass times its original real dilation factor. -/
theorem lintegral_norm_sq_cuspWeylProfile (χ : ℝ → ℂ) (hχ : Measurable χ)
    (k c L : ℝ) (hL : 0 < L) :
    (∫⁻ t : ℝ, ENNReal.ofReal (‖cuspWeylProfile χ k c L t‖ ^ 2)) =
      ENNReal.ofReal L * ∫⁻ t : ℝ, ENNReal.ofReal (‖χ t‖ ^ 2) := by
  simp only [norm_cuspWeylProfile]
  have hF : Measurable (fun t => ENNReal.ofReal (‖χ t‖ ^ 2)) := (hχ.norm.pow_const 2).ennreal_ofReal
  have hT : Measurable (fun t : ℝ => (t - c) / L) := (measurable_id.sub_const c).div_const L
  rw [← lintegral_map hF hT, map_volume_logProfile_rescale c L hL, lintegral_smul_measure]
  rfl

/-- The packet is supported in the same finite physical range of logarithmic
heights as the envelope under the chosen affine change. -/
theorem tsupport_cuspWeylProfile_subset (χ : ℝ → ℂ) (hχ : tsupport χ ⊆ Icc (-1 : ℝ) 1)
    (k c L : ℝ) (hL : 0 < L) :
    tsupport (cuspWeylProfile χ k c L) ⊆ Icc (c - L) (c + L) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have hχT : (t - c) / L ∈ tsupport χ := subset_closure (by
    intro h
    exact ht (by simp [cuspWeylProfile, h]))
  obtain ⟨hLo, hHi⟩ := hχ hχT
  have hL' := (le_div_iff₀ hL).mp hLo
  have hR' := (div_le_iff₀ hL).mp hHi
  exact ⟨by linarith, by linarith⟩

/-- Positive widths tending to infinity, with pairwise disjoint closed
logarithmic strips for the actual radial packets. -/
theorem exists_disjoint_logProfile_windows :
    ∃ c L : ℕ → ℝ, (∀ n, 0 < L n ∧ 0 < c n - L n) ∧
      Tendsto L Filter.atTop Filter.atTop ∧
      Pairwise (Disjoint on fun n => Icc (c n - L n) (c n + L n)) := by
  let L (n : ℕ) := (n : ℝ) + 1
  let c (n : ℕ) := 4 * L n ^ 2
  have hL (n : ℕ) : 1 ≤ L n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  refine ⟨c, L, ?_, ?_, ?_⟩
  · intro n
    have hp : 0 < L n := zero_lt_one.trans_le (hL n)
    have hSq : L n ≤ L n ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left (hL n) hp.le]
    exact ⟨hp, by dsimp only [c]; nlinarith only [hp, hSq]⟩
  · have hN : Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
    exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) hN
  · have hD (i j : ℕ) (h : i < j) :
        Disjoint (Icc (c i - L i) (c i + L i)) (Icc (c j - L j) (c j + L j)) := by
      have hNat : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr h
      have hGap : L i + 1 ≤ L j := by
        simp only [L, Nat.cast_add, Nat.cast_one] at hNat ⊢
        linarith
      have hP : 0 ≤ L i + L j := by linarith [hL i, hL j]
      have hProd := mul_le_mul_of_nonneg_right (show 1 ≤ L j - L i by linarith) hP
      have hLess : c i + L i < c j - L j := by
        dsimp only [c]
        nlinarith only [hProd, hL i, hL j]
      exact disjoint_left.mpr fun t hi hj => (lt_of_le_of_lt hi.2 hLess).not_ge hj.1
    intro i j h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact hD i j hlt
    · exact (hD j i hgt).symm

end WP.Analysis
