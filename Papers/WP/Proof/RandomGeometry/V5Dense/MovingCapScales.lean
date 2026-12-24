import Papers.WP.Proof.RandomGeometry.V5Dense.DenseEpsilonScale
import Papers.WP.Proof.RandomGeometry.V5Dense.DensePhysicalWaist

/-! Simultaneous cap scales for dense growth at and above cubic cusp counts. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.DenseScales
open Set Filter WP.Analysis WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.DenseCapCount WP.V5.DenseShifts
open scoped Topology

/-- Algebraic identities for the cap count, overlap cost and the cubic tail cost.
Here x is the cube root of the number of cusps and y the eighth root of the genus. -/
private theorem moving_cap_costs (x y Q : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Q * (y⁻¹) ^ 2 * ((x / y) ^ 2) ^ (-3 / 2 : ℝ) = Q / x ^ 3 * y ∧
    Q * (y⁻¹) ^ 2 * ((x / y) ^ 2) ^ (-3 / 2 : ℝ) * (y⁻¹) ^ 2 = Q / x ^ 3 / y ∧
    (x ^ 3) ^ 2 / Real.sqrt (y ^ 8) * (y⁻¹ / (x / y) ^ 2) ^ 3 = y⁻¹ := by
  have hp : ((x / y) ^ 2) ^ (-3 / 2 : ℝ) = ((x / y) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast_mul (div_pos hx hy).le,
      show (↑(2 : ℕ) : ℝ) * (-3 / 2) = -(↑(3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (div_pos hx hy).le, Real.rpow_natCast]
  have hs : Real.sqrt (y ^ 8) = y ^ 4 := by
    rw [show y ^ 8 = (y ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hp, hs]
  constructor
  · field_simp
  constructor <;> field_simp

private theorem moving_cap_domination (x y θ : ℝ) (hx : 0 < x) (hy : 1 ≤ y)
    (hθ : 1 ≤ θ * y) (h : θ ≤ x ^ 3 / (y ^ 8) ^ 3) :
    y ≤ (x / y) ^ 2 ∧ y ^ 6 / x ≤ y⁻¹ := by
  have hy0 : 0 < y := by linarith
  have ha : y ^ 7 ≤ x := by
    apply (pow_le_pow_iff_left₀ (by positivity) hx.le (by decide : 3 ≠ 0)).mp
    calc
      (y ^ 7) ^ 3 ≤ y ^ 23 := by rw [← pow_mul]; exact pow_le_pow_right₀ hy (by decide)
      _ ≤ θ * (y ^ 8) ^ 3 := by
        convert mul_le_mul_of_nonneg_right hθ (show 0 ≤ y ^ 23 by positivity) using 1 <;> ring
      _ ≤ x ^ 3 := (le_div_iff₀ (by positivity)).mp h
  refine ⟨?_, ?_⟩
  · rw [div_pow, le_div_iff₀ (by positivity)]
    calc
      y * y ^ 2 = y ^ 3 := by ring
      _ ≤ (y ^ 7) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_right₀ hy (by decide)
      _ ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
  · rw [← one_div, div_le_div_iff₀ hx hy0, one_mul]
    simpa only [show y ^ 6 * y = y ^ 7 by ring] using ha

/-- On the nonsubcubic range we can choose a shrinking waist and a growing cap
width with divergent first moment and vanishing nesting and cusp-zero costs.
Only the actual saddle asymptotics are used, with no upper bound on density. -/
theorem moving_cap_scales (n : ℕ → ℕ) (hn : DenseGrowth n)
    (θ : ℝ) (hθ : 0 < θ) (hHigh : ∀ᶠ g in atTop, θ ≤ (n g : ℝ) / (g : ℝ) ^ 3) :
    ∃ K L : ℕ → ℝ, Tendsto K atTop atTop ∧ Tendsto L atTop (𝓝 0) ∧
      (∀ᶠ g in atTop, 0 < L g) ∧
      Tendsto (fun g => denseEpsilon g (n g) * K g) atTop (𝓝 0) ∧
      Tendsto (fun g => denseQ g (n g) * (L g) ^ 2 * (K g) ^ (-3 / 2 : ℝ)) atTop atTop ∧
      Tendsto (fun g => denseQ g (n g) * (L g) ^ 2 * (K g) ^ (-3 / 2 : ℝ) * (L g) ^ 2)
        atTop (𝓝 0) ∧
      Tendsto (fun g => (n g : ℝ) ^ 2 / Real.sqrt (g : ℝ) * (L g / K g) ^ 3 +
        (L g / K g) / Real.sqrt (n g : ℝ)) atTop (𝓝 0) := by
  let x (g : ℕ) := (n g : ℝ) ^ (1 / 3 : ℝ)
  let y (g : ℕ) := (g : ℝ) ^ (1 / 8 : ℝ)
  let K (g : ℕ) := (x g / y g) ^ 2
  let L (g : ℕ) := (y g)⁻¹
  have hx (g : ℕ) : x g ^ 3 = (n g : ℝ) := by
    dsimp only [x]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hy (g : ℕ) : y g ^ 8 = (g : ℝ) := by
    dsimp only [y]
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hyT : Tendsto y atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ)<1 / 8)).comp tendsto_natCast_atTop_atTop
  have hnT : Tendsto (fun g => (n g : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (dense_cusps_tendsto n hn)
  have hL : Tendsto L atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hyT
  have hpos : ∀ᶠ g in atTop, 0 < x g ∧ 0 < y g := by
    filter_upwards [hnT.eventually_gt_atTop 0, hyT.eventually_gt_atTop 0] with g hng hg
    exact ⟨Real.rpow_pos_of_pos hng _, hg⟩
  have hd : ∀ᶠ g in atTop, y g ≤ K g ∧ y g ^ 6 / x g ≤ L g := by
    filter_upwards [hpos, hyT.eventually_ge_atTop 1,
      (hyT.const_mul_atTop hθ).eventually_ge_atTop 1, hHigh] with g hg h1 h2 h3
    exact moving_cap_domination _ _ θ hg.1 h1 h2 (by rw [hx, hy]; exact h3)
  have hK : Tendsto K atTop atTop := tendsto_atTop_mono' atTop (hd.mono fun _ h => h.1) hyT
  have hr : Tendsto (fun g => y g ^ 6 / x g) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL
      (hpos.mono fun _ h => div_nonneg (pow_nonneg h.2.le 6) h.1.le)
      (hd.mono fun _ h => h.2)
  have hQ := actual_Q_cusp_ratio n hn
  have hD : 0 < xCritical / (4 * physicalP) := by
    have hp : 0 < physicalP := by unfold physicalP; positivity
    exact div_pos critical_x_pos (by positivity)
  refine ⟨K, L, hK, hL, hpos.mono (fun _ h => inv_pos.mpr h.2), ?_, ?_, ?_, ?_⟩
  · have ht := (actual_epsilon_cusp_genus_ratio n hn).mul hr
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [hpos] with g hg
    change denseEpsilon g (n g) * (n g : ℝ) / (g : ℝ) * (y g ^ 6 / x g) =
      denseEpsilon g (n g) * (x g / y g) ^ 2
    rw [← hx g, ← hy g]
    field_simp [hg.1, hg.2]
  · apply (hQ.pos_mul_atTop hD hyT).congr'
    filter_upwards [hpos] with g hg
    simpa only [hx] using
      (moving_cap_costs _ _ (denseQ g (n g)) hg.1 hg.2).1.symm
  · apply (hQ.div_atTop hyT).congr'
    filter_upwards [hpos] with g hg
    simpa only [hx] using
      (moving_cap_costs _ _ (denseQ g (n g)) hg.1 hg.2).2.1.symm
  · have ht := hL.add ((hL.div_atTop hK).div_atTop (Real.tendsto_sqrt_atTop.comp hnT))
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards [hpos] with g hg
    exact congrArg (· + (L g / K g) / Real.sqrt (n g : ℝ))
      (by simpa only [hx, hy] using (moving_cap_costs _ _ 0 hg.1 hg.2).2.2.symm)

end WP.V5.DenseScales
