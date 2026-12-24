import Papers.WP.Proof.Local.MarkedSpatialProjection

/-! Deterministic envelopes at the fourth-root spatial scale.
The weight may depend on the size, e.g. after a change of leaf count. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

def coeff (K : ℝ) (r : ℕ) := 1 + K * momentConst r
def meanAbs (r : ℕ) := (oneStep (slotPower (r+1))).toReal
def totalConst (K : ℝ) (r : ℕ) := coeff K r + K * meanAbs r
def pairConst (K : ℝ) := 2 * sigmaSq + 5 * coeff K 1

theorem coeff_pos {K : ℝ} (hK : 0 ≤ K) (r : ℕ) : 0 < coeff K r := by
  have h := momentConst_nonneg r
  unfold coeff
  positivity

theorem totalConst_pos {K : ℝ} (hK : 0 ≤ K) (r : ℕ) : 0 < totalConst K r :=
  add_pos_of_pos_of_nonneg (coeff_pos hK r) (mul_nonneg hK ENNReal.toReal_nonneg)

theorem pairConst_pos {K : ℝ} (hK : 0 ≤ K) : 0 < pairConst K := by
  have ha := coeff_pos hK 1
  have hσ : 0 ≤ sigmaSq := ENNReal.toReal_nonneg
  unfold pairConst
  positivity

variable {J : Type} [Fintype J]

theorem normSum_nonneg (b : J → ℝ) : 0 ≤ normSum b := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem pairErr_le {b : J → ℝ} {K B L : ℝ}
    (hK : 0 ≤ K) (hB : 1 ≤ B) (hb : normSum b ≤ L / B ^ 16) :
    pairErr b (coeff K 1 * B ^ 18) ≤ L^2 * pairConst K / B ^ 14 := by
  have hσ : 0 ≤ sigmaSq := ENNReal.toReal_nonneg
  have ha := coeff_pos hK 1
  have hB0 : 0 < B := by linarith
  have h1 : 2 * sigmaSq + 5 * (coeff K 1 * B ^ 18) ≤ pairConst K * B ^ 18 := by
    rw [pairConst, add_mul, mul_assoc 5]
    exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB)) le_rfl
  unfold pairErr
  refine (div_le_self (by have := normSum_nonneg b; positivity) (by norm_num)).trans ?_
  refine (mul_le_mul (pow_le_pow_left₀ (normSum_nonneg _) hb 2) h1 (by positivity)
    (sq_nonneg _)).trans ?_
  exact le_of_eq (by field_simp)

theorem sum_moments_le {s : MarkedSpatialShape} (p : J → List ℕ) {D r : ℕ} {K B : ℝ}
    (hK : 0 ≤ K) (hB : 1 ≤ B) (hD : (D : ℝ) ≤ K * B ^ 32)
    (hp : ∀ j, p j ∈ s.cylinder.rankPaths) (hd : ∀ j, (p j).length ≤ D)
    (h : s.code ∉ badPrefix r D (coeff K r * B ^ 18)) :
    (∑ j, s.pathMoment r (p j)) ≤ Fintype.card J * (totalConst K r * B ^ 32) := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun j _ => ?_
  have hu := (abs_lt.mp (pathMoment_bound h (p j) (hp j) (hd j))).2
  have hm : 0 ≤ meanAbs r := ENNReal.toReal_nonneg
  have hc := coeff_pos hK r
  rw [totalConst,add_mul,mul_right_comm K]
  exact (sub_lt_iff_lt_add.mp hu).le.trans (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by decide)) hc.le)
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (hd j)).trans hD) hm))

def pairScale (K L B : ℝ) := L ^ 2 * pairConst K / B ^ 14

def projectionScale (n : ℕ) (K L B : ℝ) :=
  L ^ 3 * (n * totalConst K 2) / B ^ 16 +
  L ^ 4 * (n * totalConst K 3) / B ^ 32 + 2 * pairScale K L B

theorem pairScale_limit (K L : ℝ) :
    Tendsto (pairScale K L) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 14 ≠ 0))

theorem projectionScale_limit (n : ℕ) (K L : ℝ) :
    Tendsto (projectionScale n K L) atTop (𝓝 0) := by
  have h₁ := (tendsto_const_nhds (x := L ^ 3 * (n * totalConst K 2))).div_atTop
    (tendsto_pow_atTop (by decide : 16 ≠ 0))
  have h₂ := (tendsto_const_nhds (x := L ^ 4 * (n * totalConst K 3))).div_atTop
    (tendsto_pow_atTop (by decide : 32 ≠ 0))
  unfold projectionScale
  simpa only [add_zero,mul_zero] using
    (h₁.add h₂).add ((tendsto_const_nhds (x := (2:ℝ))).mul (pairScale_limit K L))

theorem scaled_error {s : MarkedSpatialShape} {b : J → ℝ} (p : J → List ℕ)
    {D : ℕ} {K L B : ℝ} (hK : 0 ≤ K) (hB : 1 ≤ B) (hb : normSum b ≤ L / B ^ 16)
    (hD : (D : ℝ) ≤ K * B ^ 32) (hs : originalOrdinaryMarkedWordLaw {s.code} ≠ 0)
    (hp : ∀ j, p j ∈ s.cylinder.rankPaths) (hd : ∀ j, (p j).length ≤ D)
    (hgood : ∀ r ∈ ({1,2,3} : Finset ℕ), s.code ∉ badPrefix r D (coeff K r * B ^ 18))
    (ha : pairScale K L B ≤ 1) :
    ‖s.mean (markedPathTest b p) [] -
      (Real.exp (-(quadratic b (sharedKernel p) / 2)) : ℂ)‖ ≤
       projectionScale (Fintype.card J) K L B := by
  have hB0 : 0 < B := by linarith
  have hpair := pairErr_le hK hB hb
  have hc : s.code ∉ covFailure D (coeff K 1 * B ^ 18) :=
    fun h => hgood 1 (by simp) (covFailure_le _ _ h)
  apply (s.normal_shared hs b p hp D hd _ hc (hpair.trans ha)).trans
  refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_left hpair (by norm_num))
  · have hh := sum_moments_le p hK hB hD hp hd (hgood 2 (by simp))
    have hn := (totalConst_pos hK 2)
    apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (pow_nonneg (normSum_nonneg b) 3))
      (by norm_num : (0:ℝ) ≤ 2)).trans
    refine (div_le_self (mul_nonneg (pow_nonneg (normSum_nonneg b) _) (by positivity))
      (by norm_num)).trans ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (normSum_nonneg _) hb 3)
      (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  · have hh := sum_moments_le p hK hB hD hp hd (hgood 3 (by simp))
    have hn := totalConst_pos hK 3
    apply (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (pow_nonneg (normSum_nonneg b) 4))
      (by norm_num : (0:ℝ) ≤ 4)).trans
    refine (div_le_self (mul_nonneg (pow_nonneg (normSum_nonneg b) _) (by positivity))
      (by norm_num)).trans ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (normSum_nonneg _) hb 4)
      (by positivity)).trans ?_
    exact le_of_eq (by field_simp)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
