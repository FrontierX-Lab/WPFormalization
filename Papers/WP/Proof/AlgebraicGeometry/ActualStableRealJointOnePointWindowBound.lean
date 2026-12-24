import Papers.WP.Proof.Statements.Coefficients

/-! The adjacent difference estimate implies strict mixed minors throughout a growing window. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

theorem windowBound {q : ℕ → ℝ} {C : ℝ} {g k : ℕ} (hc : 0 < C)
    (hg : 2 ≤ g) (hk : 1 ≤ k) (ht : k < 3 * g - 2)
    (hw : max 2 (12 * C) * (k : ℝ) ^ 2 ≤ (g : ℝ)) (h₀ : q 0 = 1)
    (h : ∀ i : ℕ, i < 3 * g - 2 →
      0 ≤ q i - q (i + 1) ∧ q i - q (i + 1) ≤ C * (i + 1) / g) :
    (2 * (k : ℝ) + 1) * ((3 * g - 2 - k : ℕ) + 1 : ℝ) * q (k - 1) * q (k + 1) <
      (2 * (k : ℝ) + 3) * ((3 * g - 2 - k : ℕ) : ℝ) * q k ^ 2 := by
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := zero_lt_one.trans_le hk₁
  have hg₀ : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hw₁ := (mul_le_mul_of_nonneg_right (le_max_left (2 : ℝ) (12 * C))
    (sq_nonneg (k : ℝ))).trans hw
  have hw₂ := (mul_le_mul_of_nonneg_right (le_max_right (2 : ℝ) (12 * C))
    (sq_nonneg (k : ℝ))).trans hw
  have hkg : 2 * k ≤ g := by
    have h' : 2 * (k : ℝ) ≤ (g : ℝ) := by nlinarith only [hw₁, hk₁]
    exact_mod_cast h'
  let m : ℝ := ((3 * g - 2 - k : ℕ) : ℝ)
  have hm : 3 * (k : ℝ) ≤ m := by
    unfold m
    exact_mod_cast (show 3 * k ≤ 3 * g - 2 - k by omega)
  have hm₀ : 0 < m := by linarith only [hk₁, hm]
  let t : ℝ := 1 / (12 * (k : ℝ))
  have hδ (i : ℕ) (hi : i < k) : q i - q (i + 1) ≤ t := by
    have hi' : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show i + 1 ≤ k by omega)
    refine (h i (hi.trans ht)).2.trans ?_
    apply (div_le_div_iff₀ hg₀ (show 0 < 12 * (k : ℝ) by positivity)).mpr
    calc
      _ ≤ C * (k : ℝ) * (12 * k) := by gcongr
      _ = 12 * C * (k : ℝ) ^ 2 := by ring
      _ ≤ _ := by rwa [one_mul]
  have hlow (i : ℕ) (hi : i ≤ k) : 1 - (i : ℝ) * t ≤ q i := by
    induction i with
    | zero => simp [h₀]
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega), hδ i hi]
  have ht₀ : 0 < t := by unfold t; positivity
  have hkt : (k : ℝ) * t = 1 / 12 := by unfold t; field_simp
  have hq (i : ℕ) (hi : i ≤ k) : 1 / 2 ≤ q i := by
    have hu := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i : ℝ) ≤ k) ht₀.le
    linarith only [hlow i hi, hu, hkt]
  have hb := hq (k - 1) (by omega)
  have ha : 0 < q k := by linarith only [hq k le_rfl]
  let A := (2 * (k : ℝ) + 1) * (m + 1)
  let B := (2 * (k : ℝ) + 3) * m
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hAB : m ≤ B - A := by unfold A B; linarith only [hm, hk₁]
  have hBt : B * t < m / 2 := by
    unfold B t
    rw [← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hm₀, mul_le_mul_of_nonneg_right hk₁ hm₀.le]
  have hstep : B * (q (k - 1) - q k) < (B - A) * q (k - 1) := by
    have hu := hδ (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk] at hu
    calc
      _ ≤ B * t := mul_le_mul_of_nonneg_left hu hB.le
      _ < m / 2 := hBt
      _ = m * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul hAB hb (by norm_num) (by linarith only [hm₀, hAB])
  have he : A * q (k - 1) < B * q k := by linarith only [hstep]
  calc
    _ ≤ A * q (k - 1) * q k :=
      mul_le_mul_of_nonneg_left (sub_nonneg.mp (h k ht).1)
        (mul_nonneg hA.le (by linarith only [hb]))
    _ < B * q k * q k := mul_lt_mul_of_pos_right he ha
    _ = _ := by rw [mul_assoc, ← sq]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint
