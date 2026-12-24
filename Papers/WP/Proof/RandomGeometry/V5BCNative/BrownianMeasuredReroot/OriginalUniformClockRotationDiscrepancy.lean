import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformClockPrefixLaw

/-! Rotating the genuine clock on the time circle preserves the vanishing discrepancy
of its actual sample, uniformly in the choice of the circular root. -/

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory

namespace WP.V5.Brownian.MeasuredReroot

/-- Rotate a unit clock time to the coordinate with origin a, keeping the half-open
unit interval convention. -/
def originalClockRotate (a x : ℝ) : ℝ :=
  if a ≤ x then x - a else x + 1 - a

theorem originalClockRotate_mem_unit {a x : ℝ} (ha : a ∈ Ico (0 : ℝ) 1)
    (hx : x ∈ Ico (0 : ℝ) 1) : originalClockRotate a x ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨ha₀, ha₁⟩ := ha
  obtain ⟨hx₀, hx₁⟩ := hx
  unfold originalClockRotate
  split_ifs with h <;> exact ⟨by linarith, by linarith⟩

/-- The strict empirical CDF measures original clocks in half-open intervals. -/
def originalClockEmpiricalCDFOpen (n : ℕ) (p : Fin n → ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin n, (if p i < t then (1 : ℝ) else 0)) / n

private theorem originalClockEmpiricalCDF_eq_sum (n : ℕ) (p : Fin n → ℝ) (t : ℝ) :
    originalClockEmpiricalCDF n p t = (∑ i : Fin n, (if p i ≤ t then (1 : ℝ) else 0)) / n := by
  unfold originalClockEmpiricalCDF originalClockCount
  rw [← Finset.sum_filter]
  simp

private theorem originalClockEmpiricalCDFOpen_nonneg (n : ℕ) (p : Fin n → ℝ) (t : ℝ) :
    0 ≤ originalClockEmpiricalCDFOpen n p t :=
  div_nonneg (Finset.sum_nonneg fun i _ => by split <;> norm_num) (Nat.cast_nonneg _)

private theorem originalClockEmpiricalCDFOpen_le (n : ℕ) (p : Fin n → ℝ) (t : ℝ) :
    originalClockEmpiricalCDFOpen n p t ≤ originalClockEmpiricalCDF n p t := by
  rw [originalClockEmpiricalCDF_eq_sum, originalClockEmpiricalCDFOpen]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : p i < t
  · simp [h, h.le]
  · rw [ite_eq_right h]
    split <;> norm_num

private theorem originalClockEmpiricalCDF_le_open (n : ℕ) (p : Fin n → ℝ) {s t : ℝ} (h : s < t) :
    originalClockEmpiricalCDF n p s ≤ originalClockEmpiricalCDFOpen n p t := by
  rw [originalClockEmpiricalCDF_eq_sum, originalClockEmpiricalCDFOpen]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : p i ≤ s
  · simp [hi, hi.trans_lt h]
  · rw [ite_eq_right hi]
    split <;> norm_num

theorem originalClockEmpiricalCDFOpen_close_of_closed (n : ℕ) (p : Fin n → ℝ)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, |originalClockEmpiricalCDF n p t - t| < ε)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |originalClockEmpiricalCDFOpen n p t - t| < 2 * ε := by
  obtain ⟨ht₀, ht₁⟩ := ht
  have hHigh := (abs_lt.mp (h t ⟨ht₀, ht₁⟩)).2
  have hLe := originalClockEmpiricalCDFOpen_le n p t
  refine abs_lt.mpr ⟨?_, by linarith⟩
  by_cases htε : t < ε
  · linarith [originalClockEmpiricalCDFOpen_nonneg n p t]
  · have hs : t - ε ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hLow := (abs_lt.mp (h (t - ε) hs)).1
    have hLe' := originalClockEmpiricalCDF_le_open n p (show t - ε < t by linarith)
    linarith

private def lowerClockIndicator (t x : ℝ) : ℝ := if x < t then 1 else 0

private theorem lowerClockIndicator_rotate_nonwrap {a x t : ℝ}
    (_ha : a ∈ Ico (0 : ℝ) 1) (hx : x ∈ Ico (0 : ℝ) 1)
    (ht : 0 ≤ t) (h : a + t ≤ 1) :
    lowerClockIndicator t (originalClockRotate a x) =
      lowerClockIndicator (a + t) x - lowerClockIndicator a x := by
  unfold lowerClockIndicator originalClockRotate
  by_cases hax : a ≤ x
  · have h' : ¬x < a := not_lt.mpr hax
    have he : x - a < t ↔ x < a + t := by constructor <;> intro hv <;> linarith
    simp [hax, h', he]
  · have hxa : x < a := lt_of_not_ge hax
    have hAt : x < a + t := by linarith
    have hRot : ¬x + 1 - a < t := by
      have hx' := hx.1
      linarith
    simp [hax, hxa, hAt, hRot]

private theorem lowerClockIndicator_rotate_wrap {a x t : ℝ}
    (_ha : a ∈ Ico (0 : ℝ) 1) (hx : x ∈ Ico (0 : ℝ) 1)
    (ht : t ≤ 1) (h : 1 < a + t) :
    lowerClockIndicator t (originalClockRotate a x) =
      1 - lowerClockIndicator a x + lowerClockIndicator (a + t - 1) x := by
  unfold lowerClockIndicator originalClockRotate
  by_cases hax : a ≤ x
  · have h' : ¬x < a := not_lt.mpr hax
    have hEnd : ¬x < a + t - 1 := by linarith
    have hRot : x - a < t := by linarith [hx.2]
    simp [hax, h', hEnd, hRot]
  · have hxa : x < a := lt_of_not_ge hax
    have he : x + 1 - a < t ↔ x < a + t - 1 := by constructor <;> intro hv <;> linarith
    simp [hax, hxa, he]

private theorem originalClockEmpiricalCDFOpen_rotation_nonwrap (n : ℕ) (p : Fin n → ℝ)
    {a t : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hp : ∀ i, p i ∈ Ico (0 : ℝ) 1)
    (ht : 0 ≤ t) (h : a + t ≤ 1) :
    originalClockEmpiricalCDFOpen n (originalClockRotate a ∘ p) t =
      originalClockEmpiricalCDFOpen n p (a + t) - originalClockEmpiricalCDFOpen n p a := by
  change (∑ i, lowerClockIndicator t (originalClockRotate a (p i))) / n =
    (∑ i, lowerClockIndicator (a + t) (p i)) / n - (∑ i, lowerClockIndicator a (p i)) / n
  simp_rw [fun i => lowerClockIndicator_rotate_nonwrap ha (hp i) ht h,
    Finset.sum_sub_distrib, sub_div]

private theorem originalClockEmpiricalCDFOpen_rotation_wrap (n : ℕ) (hn : n ≠ 0) (p : Fin n → ℝ)
    {a t : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hp : ∀ i, p i ∈ Ico (0 : ℝ) 1)
    (ht : t ≤ 1) (h : 1 < a + t) :
    originalClockEmpiricalCDFOpen n (originalClockRotate a ∘ p) t =
      1 - originalClockEmpiricalCDFOpen n p a + originalClockEmpiricalCDFOpen n p (a + t - 1) := by
  change (∑ i, lowerClockIndicator t (originalClockRotate a (p i))) / n =
    1 - (∑ i, lowerClockIndicator a (p i)) / n +
      (∑ i, lowerClockIndicator (a + t - 1) (p i)) / n
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp_rw [fun i => lowerClockIndicator_rotate_wrap ha (hp i) ht h,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, add_div, sub_div]
  simp [hn']

/-- Uniform clock discrepancy stays small after rotating by any actual physical root. -/
theorem originalClockEmpiricalCDFOpen_rotation_close (n : ℕ) (hn : n ≠ 0) (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Ico (0 : ℝ) 1) {ε : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, |originalClockEmpiricalCDFOpen n p t - t| < ε)
    {a t : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |originalClockEmpiricalCDFOpen n (originalClockRotate a ∘ p) t - t| < 2 * ε := by
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.le⟩
  have hA := abs_lt.mp (h a ha')
  by_cases hs : a + t ≤ 1
  · rw [originalClockEmpiricalCDFOpen_rotation_nonwrap n p ha hp ht.1 hs]
    have hB := abs_lt.mp (h (a + t) ⟨add_nonneg ha.1 ht.1, hs⟩)
    exact abs_lt.mpr ⟨by linarith [hA.2, hB.1], by linarith [hA.1, hB.2]⟩
  · rw [originalClockEmpiricalCDFOpen_rotation_wrap n hn p ha hp ht.2 (lt_of_not_ge hs)]
    have hx : a + t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ha.2, ht.2]⟩
    have hB := abs_lt.mp (h _ hx)
    exact abs_lt.mpr ⟨by linarith [hA.2, hB.1], by linarith [hA.1, hB.2]⟩

end WP.V5.Brownian.MeasuredReroot
