import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalWallAxis
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalTransport
/-! A cusp of width one and a pair of translated boundary axes. We use
signed lifts in SL(2, ℝ) so that the trace of the boundary is positive. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspTrace

open scoped MatrixGroups
open WP.Geometry.HyperbolicGaps.Normal

abbrev tr (A : SL(2, ℝ)) := Matrix.trace A.val

def scale (A : SL(2, ℝ)) : ℝ := (A 1 0)⁻¹

def half (A : SL(2, ℝ)) : ℝ := tr A * scale A / 2

def center (A : SL(2, ℝ)) : ℝ := (A 0 0 - A 1 1) * scale A / 2

variable (A B : SL(2, ℝ))

lemma scale_pos (hA : 0 < A 1 0) : 0 < scale A := inv_pos.mpr hA

lemma scaled₁₀ (hA : 0 < A 1 0) : A 1 0 * scale A = 1 := mul_inv_cancel₀ hA.ne'

lemma scaled₀₀ : A 0 0 * scale A = center A + half A := by
  rw [center, half, tr, Matrix.trace_fin_two]
  ring

lemma scaled₁₁ : A 1 1 * scale A = half A - center A := by
  rw [center, half, tr, Matrix.trace_fin_two]
  ring

lemma scaled₀₁ (hA : 0 < A 1 0) :
    A 0 1 * scale A = half A ^ 2 - center A ^ 2 - scale A ^ 2 := by
  have h := A.property
  rw [Matrix.det_fin_two] at h
  calc
    _ = (A 0 1 * scale A) * (A 1 0 * scale A) := by rw [scaled₁₀ A hA, mul_one]
    _ = (A 0 0 * scale A) * (A 1 1 * scale A) - scale A ^ 2 := by
      linear_combination - scale A ^ 2 * h
    _ = _ := by rw [scaled₀₀, scaled₁₁]; ring

lemma product_trace (hA : 0 < A 1 0) (hB : 0 < B 1 0) :
    tr (A * B) * (scale A * scale B) =
      (half A + half B) ^ 2 - scale A ^ 2 - scale B ^ 2 - (center A - center B) ^ 2 := by
  calc
    _ = (A 0 0 * scale A) * (B 0 0 * scale B) + (A 0 1 * scale A) * (B 1 0 * scale B) +
        (A 1 0 * scale A) * (B 0 1 * scale B) + (A 1 1 * scale A) * (B 1 1 * scale B) := by
      simp only [tr, Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.mul_apply, Fin.sum_univ_two]
      ring
    _ = _ := by
      rw [scaled₀₀, scaled₀₀ B, scaled₀₁ A hA, scaled₀₁ B hB, scaled₁₀ A hA, scaled₁₀ B hB,
        scaled₁₁, scaled₁₁ B]
      ring

lemma trace_sum : tr (A * B) + tr (A * B⁻¹) = tr A * tr B := by
  simp only [tr, Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  dsimp
  ring

lemma reversed_trace (hA : 0 < A 1 0) (hB : 0 < B 1 0) :
    tr (A * B⁻¹) * (scale A * scale B) =
      (center A - center B) ^ 2 + scale A ^ 2 + scale B ^ 2 - (half A - half B) ^ 2 := by
  have hs : tr A * tr B * (scale A * scale B) = 4 * half A * half B := by
    unfold half
    ring
  rw [show tr (A * B⁻¹) = tr A * tr B - tr (A * B) by linarith [trace_sum A B], sub_mul, hs,
    product_trace A B hA hB]
  ring

lemma outside_formula (hA : 0 < A 1 0) (x y : ℝ) (hy : 0 ≤ y)
    (h : 0 ≤ (A 1 0 * x ^ 2 + (A 1 1 - A 0 0) * x - A 0 1) * y) (hy' : y ≠ 0) :
    half A ^ 2 - scale A ^ 2 ≤ (x - center A) ^ 2 := by
  have h' := nonneg_of_mul_nonneg_left h (lt_of_le_of_ne hy hy'.symm)
  have h'' := mul_nonneg h' (scale_pos A hA).le
  have hi : (A 1 0 * x ^ 2 + (A 1 1 - A 0 0) * x - A 0 1) * scale A =
      (x - center A) ^ 2 - half A ^ 2 + scale A ^ 2 := by
    linear_combination x ^ 2 * scaled₁₀ A hA + x * scaled₁₁ A - x * scaled₀₀ A - scaled₀₁ A hA
  linarith

lemma outside (hA : 0 < A 1 0) (hB : 0 < B 1 0)
    (h : 0 ≤ (B⁻¹ * A * B) 1 0) :
    half A ^ 2 - scale A ^ 2 ≤ (center B + half B - center A) ^ 2 := by
  apply outside_formula A hA _ (B 1 0 ^ 2) (sq_nonneg _)
  · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at h
    dsimp at h
    rw [← scaled₀₀, scale]
    field_simp
    linarith
  · positivity

lemma outside_inv (hA : 0 < A 1 0) (hB : 0 < B 1 0)
    (h : 0 ≤ (B * A * B⁻¹) 1 0) :
    half A ^ 2 - scale A ^ 2 ≤ (center B - half B - center A) ^ 2 := by
  apply outside_formula A hA _ (B 1 0 ^ 2) (sq_nonneg _)
  · simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] at h
    dsimp at h
    rw [← neg_sub (half B) (center B), ← scaled₁₁, scale]
    field_simp
    linarith
  · positivity

def Avoids : Prop := 0 ≤ (B⁻¹ * A * B) 1 0 ∧ 0 ≤ (B * A * B⁻¹) 1 0

lemma outside_mean (hA : 0 < A 1 0) (hB : 0 < B 1 0) (h : Avoids A B) :
    half A ^ 2 - scale A ^ 2 ≤ (center A - center B) ^ 2 + half B ^ 2 := by
  linarith [outside A B hA hB h.1, outside_inv A B hA hB h.2]

lemma half_pos (hA : 0 < A 1 0) (ht : 2 ≤ tr A) : 0 < half A := by
  unfold half
  have ht' : 0 < tr A := by linarith
  have hs := scale_pos A hA
  positivity

lemma reversed_nonnegative (hA : 0 < A 1 0) (hB : 0 < B 1 0)
    (hb : 2 ≤ tr B) (h : Avoids A B) (hl : half B ≤ half A) :
    0 ≤ tr (A * B⁻¹) := by
  refine nonneg_of_mul_nonneg_left ?_ (mul_pos (scale_pos A hA) (scale_pos B hB))
  rw [reversed_trace A B hA hB]
  nlinarith only [outside_mean A B hA hB h, sq_nonneg (scale B),
    mul_nonneg (half_pos B hB hb).le (sub_nonneg.mpr hl)]

lemma reversed_nonnegative' (hA : 0 < A 1 0) (hB : 0 < B 1 0)
    (ha : 2 ≤ tr A) (h : Avoids B A) (hl : half A ≤ half B) :
    0 ≤ tr (A * B⁻¹) := by
  have he : tr (A * B⁻¹) = tr (B * A⁻¹) := by
    have hc : tr (A * B) = tr (B * A) := Matrix.trace_mul_comm _ _
    linarith [trace_sum A B, trace_sum B A]
  rw [he]
  exact reversed_nonnegative B A hB hA ha h hl

lemma negative_of_product (ha : 2 < tr A) (hb : 2 ≤ tr B) (ho : tr B ≤ tr A)
    (h : tr (A * B) * tr (A * B⁻¹) ≤ tr B ^ 2)
    (hn : 2 ≤ |tr (A * B)|) (hi : 2 ≤ |tr (A * B⁻¹)|)
    (hr : 0 ≤ tr (A * B⁻¹)) : tr (A * B) ≤ -2 := by
  rw [abs_of_nonneg hr] at hi
  rcases le_abs.mp hn with hp | hp
  · have hu := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hi)
    have hs : 0 < (tr A - 2) * tr B := mul_pos (sub_pos.mpr ha) (by linarith)
    have he := mul_nonneg (sub_nonneg.mpr ho) (show 0 ≤ tr B by linarith)
    nlinarith only [hu, h, hs, he, trace_sum A B, hb]
  · linarith

lemma distance (hA : 0 < A 1 0) (hB : 0 < B 1 0) (ht : tr (A * B) ≤ -2) :
    (half A + half B) ^ 2 ≤ (center A - center B) ^ 2 + (scale A - scale B) ^ 2 := by
  have h := mul_le_mul_of_nonneg_right ht (mul_pos (scale_pos A hA) (scale_pos B hB)).le
  rw [product_trace A B hA hB] at h
  linarith

lemma distance' (hA : 0 < A 1 0) (hB : 0 < B 1 0) (ht : tr (A * B) ≤ -2) :
    half A + half B ≤ |center A - center B| + |scale A - scale B| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq |center A - center B|, sq_abs, sq_abs]
  linarith [distance A B hA hB ht, mul_nonneg (abs_nonneg (center A - center B))
    (abs_nonneg (scale A - scale B))]

def WallPair : Prop :=
  Avoids A B ∧ tr (A * B) * tr (A * B⁻¹) ≤ tr B ^ 2 ∧
    2 ≤ |tr (A * B)| ∧ 2 ≤ |tr (A * B⁻¹)|

def Short : Prop := 0 < A 1 0 ∧ 2 < tr A ∧ 2 ≤ A 1 0 - tr A ∧ A 1 0 - tr A ≤ tr A

lemma quarter_half (h : Short A) : 1 / 4 ≤ half A := by
  have hq := mul_le_mul_of_nonneg_right h.2.2.2 (scale_pos A h.1).le
  rw [sub_mul, scaled₁₀ A h.1] at hq
  unfold half
  linarith

lemma quarter_scale (h : Short A) : scale A < 1 / 4 := by
  have hq := mul_le_mul_of_nonneg_right h.2.2.1 (scale_pos A h.1).le
  rw [sub_mul, scaled₁₀ A h.1] at hq
  have ht := mul_lt_mul_of_pos_right h.2.1 (scale_pos A h.1)
  linarith

lemma difference (hA : Short A) (hB : Short B) : |scale A - scale B| < 1 / 4 := by
  have ha := scale_pos A hA.1
  have hb := scale_pos B hB.1
  rw [abs_lt]
  constructor <;> linarith [quarter_scale A hA, quarter_scale B hB]

lemma negative (hA : Short A) (hB : Short B) (ho : tr B ≤ tr A)
    (hp : WallPair A B) (hv : Avoids B A) : tr (A * B) ≤ -2 := by
  apply negative_of_product A B hA.2.1 hB.2.1.le ho hp.2.1 hp.2.2.1 hp.2.2.2
  rcases le_total (half B) (half A) with h|h
  · exact reversed_nonnegative A B hA.1 hB.1 hB.2.1.le hp.1 h
  exact reversed_nonnegative' A B hA.1 hB.1 hA.2.1.le hv h

theorem incompatible (C : SL(2, ℝ)) (hA : Short A) (hB : Short B)
    (ho : tr B ≤ tr A) (hp : WallPair A B) (hv : Avoids B A) (hu : WallPair A C)
    (hc : C 1 0 = B 1 0) (ht : tr C = B 1 0 - tr B)
    (hx : |center A - center B| + |center A - center C| = 1 / 2) : False := by
  have hC : 0 < C 1 0 := by rw [hc]; exact hB.1
  have hr : scale C = scale B := by rw [scale, hc]; rfl
  have hhalf : half C = 1 / 2 - half B := by
    rw [half, ht, hr, sub_mul, scaled₁₀ B hB.1, half]
    ring
  have hc₂ : 2 ≤ tr C := by rw [ht]; exact hB.2.2.1
  have ho' : tr C ≤ tr A := by rw [ht]; exact hB.2.2.2.trans ho
  have hle : half C ≤ half A := by
    linarith [quarter_half A hA, quarter_half B hB]
  have hneg := negative_of_product A C hA.2.1 hc₂ ho' hu.2.1 hu.2.2.1 hu.2.2.2
    (reversed_nonnegative A C hA.1 hC hc₂ hu.1 hle)
  have h₁ := distance' A B hA.1 hB.1 (negative A B hA hB ho hp hv)
  have h₂ := distance' A C hA.1 hC hneg
  rw [hr, hhalf] at h₂
  linarith [difference A B hA hB, quarter_half A hA]

open WP.Geometry.HyperbolicModel.Axial.AxisClassification

def translations : Multiplicative ℝ →* SL(2, ℝ) where
  toFun t := unipotent t.toAdd
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipotent]
  map_mul' x y := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipotent, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

abbrev cusp : SL(2, ℝ) := unipotent (-1)

lemma cusp_zpow (n : ℤ) : cusp ^ n = unipotent (-(n : ℝ)) := by
  have h := (map_zpow translations (Multiplicative.ofAdd (-1 : ℝ)) n).symm
  change cusp ^ n = unipotent (n • (-1 : ℝ)) at h
  simpa using h

def shift (n : ℤ) := cusp ^ n * A * (cusp ^ n)⁻¹

lemma shift_lower (n : ℤ) : shift A n 1 0 = A 1 0 := by
  rw [shift, cusp_zpow]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [unipotent]

lemma shift_trace (n : ℤ) : tr (shift A n) = tr A := by
  rw [shift, cusp_zpow]
  simp only [tr, Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [unipotent]
  ring

lemma shift_short (n : ℤ) (h : Short A) : Short (shift A n) := by
  simpa only [Short, shift_lower, shift_trace] using h

lemma shift_center (n : ℤ) (hA : 0 < A 1 0) :
    center (shift A n) = center A - (n : ℝ) := by
  have h₁ : shift A n 0 0 = A 0 0 - (n : ℝ) * A 1 0 := by
    rw [shift, cusp_zpow]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [unipotent]
    ring
  have h₂ : shift A n 1 1 = A 1 1 + (n : ℝ) * A 1 0 := by
    rw [shift, cusp_zpow]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [unipotent]
    ring
  have hs : scale (shift A n) = scale A := by rw [scale, shift_lower]; rfl
  unfold center
  rw [h₁, h₂, hs]
  linear_combination - (n : ℝ) * scaled₁₀ A hA

def partner : SL(2, ℝ) := -(A * cusp)⁻¹

lemma partner_lower : partner A 1 0 = A 1 0 := by
  simp [partner, cusp, unipotent, Matrix.adjugate_fin_two]

lemma partner_trace : tr (partner A) = A 1 0 - tr A := by
  simp [partner, cusp, unipotent, tr, Matrix.trace_fin_two, Matrix.adjugate_fin_two]
  ring

lemma partner_center (hA : 0 < A 1 0) : center (partner A) = center A + 1 / 2 := by
  have hs : scale (partner A) = scale A := by rw [scale, partner_lower]; rfl
  unfold center
  rw [hs]
  simp [partner, cusp, unipotent, Matrix.adjugate_fin_two]
  linear_combination (1 / 2) * scaled₁₀ A hA

theorem neighbors (hB : 0 < B 1 0) :
    ∃ n m : ℤ, |center A - center (shift B n)| +
      |center A - center (shift (partner B) m)| = 1 / 2 := by
  let n := ⌊center B - center A + 1 / 2⌋
  have h₁ : (n : ℝ) ≤ center B - center A + 1 / 2 := Int.floor_le _
  have h₂ : center B - center A + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hh : 0 < partner B 1 0 := by rw [partner_lower]; exact hB
  by_cases h : center B - (n : ℝ) ≤ center A
  · refine ⟨n, n, ?_⟩
    rw [shift_center B n hB, shift_center _ n hh, partner_center B hB,
      abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    ring
  refine ⟨n, n + 1, ?_⟩
  rw [shift_center B n hB, shift_center _ _ hh, partner_center B hB,
    Int.cast_add, Int.cast_one, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
  ring

def inWall (K X : SL(2, ℝ)) : SL(2, ℝ) := K⁻¹ * X * K

def Diag (D : SL(2, ℝ)) : Prop := D 0 1 = 0 ∧ D 1 0 = 0

def Action (X : SL(2, ℝ)) : Prop := Diag X ∨ aligned X ∨ aligned (-X)

def Wall (G : Subgroup SL(2, ℝ)) : Prop :=
  ∃ K, Diag (inWall K A) ∧ ∀ X ∈ G, Action (inWall K X)

lemma trace_inWall (K : SL(2, ℝ)) : tr (inWall K A) = tr A := by
  have he : tr (inWall K A) = tr (K * (K⁻¹ * A)) := Matrix.trace_mul_comm _ _
  rw [he, mul_inv_cancel_left]

lemma mul_inWall (K : SL(2, ℝ)) : inWall K (A * B) = inWall K A * inWall K B := by
  unfold inWall
  group

lemma inv_inWall (K : SL(2, ℝ)) : inWall K A⁻¹ = (inWall K A)⁻¹ := by
  unfold inWall
  group

lemma diag_commute (ha : Diag A) (hb : Diag B) : Commute A B := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2, mul_comm]

lemma upper_product (ha : Diag A) (hb : aligned B ∨ aligned (-B)) :
    tr (A * B) * tr (A * B⁻¹) ≤ tr B ^ 2 := by
  have hn : B 0 0 * B 1 1 ≤ 0 := by
    rcases hb with h|h
    · exact (mul_neg_of_pos_of_neg h.1 h.2.2.2).le
    have h' := mul_neg_of_pos_of_neg h.1 h.2.2.2
    simpa using h'.le
  have hd := A.property
  rw [Matrix.det_fin_two, ha.1, zero_mul, sub_zero] at hd
  have hi : tr (A * B) * tr (A * B⁻¹) - tr B ^ 2 =
      (A 0 0 - A 1 1) ^ 2 * (B 0 0 * B 1 1) := by
    simp only [tr, Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, ha.1, ha.2]
    dsimp
    linear_combination (B 0 0 + B 1 1) ^ 2 * hd
  exact sub_nonpos.mp (hi.trans_le (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn))

lemma translated_product (G : Subgroup SL(2, ℝ)) (h : Wall A G) (hb : B ∈ G)
    (hne : ¬ Commute A B) : tr (A * B) * tr (A * B⁻¹) ≤ tr B ^ 2 := by
  obtain ⟨K, hK, hk⟩ := h
  rcases hk B hb with h|h
  · exfalso
    apply hne
    have he := (diag_commute _ _ hK h).eq
    rwa [← mul_inWall, ← mul_inWall, inWall, inWall, mul_left_inj, mul_right_inj] at he
  have hh := upper_product _ _ hK h
  rwa [← inv_inWall, ← mul_inWall, ← mul_inWall, trace_inWall, trace_inWall, trace_inWall] at hh

lemma cusp_action (K : SL(2, ℝ)) (hk : Action (inWall K cusp)) :
    K 1 0 * K 1 1 < -1 := by
  have hd := K.property
  rw [Matrix.det_fin_two] at hd
  have hx : inWall K cusp 0 1 = -(K 1 1 ^ 2) := by
    simp only [inWall, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [cusp, unipotent]
    ring
  have hy : inWall K cusp 1 0 = K 1 0 ^ 2 := by
    simp only [inWall, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [cusp, unipotent]
    ring
  have hz : inWall K cusp 1 1 = 1 + K 1 0 * K 1 1 := by
    simp only [inWall, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [cusp, unipotent]
    linarith
  rcases hk with h|h|h
  · have h₁ : K 1 0 = 0 := by nlinarith [h.2]
    have h₂ : K 1 1 = 0 := by nlinarith [h.1]
    rw [h₁, h₂] at hd
    norm_num at hd
  · linarith [h.2.2.2]
  · have h₁ := h.2.2.1
    rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, hy] at h₁
    linarith [sq_nonneg (K 1 0)]

lemma lower_entry (K : SL(2, ℝ)) (h : Diag (inWall K A)) :
    A 1 0 = ((inWall K A) 0 0 - (inWall K A) 1 1) * (K 1 0 * K 1 1) := by
  have he : K * inWall K A * K⁻¹ = A := by unfold inWall; group
  calc
    _ = (K * inWall K A * K⁻¹) 1 0 := by rw [he]
    _ = _ := by
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, h.1, h.2]
      dsimp
      ring

variable (G : Subgroup SL(2, ℝ))

lemma move_action (K : SL(2, ℝ)) (hk : ∀ X ∈ G, Action (inWall K X))
    (hb : B ∈ G) : ∀ X ∈ G, Action (inWall (B⁻¹ * K) X) := by
  intro X hX
  rw [show inWall (B⁻¹ * K) X = inWall K (B * X * B⁻¹) by unfold inWall; group]
  exact hk _ (G.mul_mem (G.mul_mem hb hX) (G.inv_mem hb))

lemma move_wall (hA : Wall A G) (hb : B ∈ G) : Wall (B⁻¹ * A * B) G := by
  obtain ⟨K, hK, hk⟩ := hA
  refine ⟨B⁻¹ * K, ?_, move_action B G K hk hb⟩
  rw [show inWall (B⁻¹ * K) (B⁻¹ * A * B) = inWall K A by unfold inWall; group]
  exact hK

lemma move_lower (hA : Wall A G) (h₀ : 0 < A 1 0) (hb : B ∈ G) (ht : cusp ∈ G) :
    0 < (B⁻¹ * A * B) 1 0 := by
  obtain ⟨K, hK, hk⟩ := hA
  have h₁ := cusp_action K (hk _ ht)
  have h₂ := cusp_action _ (move_action B G K hk hb _ ht)
  have he : inWall (B⁻¹ * K) (B⁻¹ * A * B) = inWall K A := by unfold inWall; group
  rw [lower_entry A K hK] at h₀
  rw [lower_entry _ (B⁻¹ * K) (he.symm ▸ hK), he]
  have hn := neg_of_mul_pos_left h₀ (by linarith)
  exact mul_pos_of_neg_of_neg hn (by linarith)

lemma avoids_of_wall (hA : Wall A G) (h₀ : 0 < A 1 0) (hb : B ∈ G) (ht : cusp ∈ G) :
    Avoids A B := by
  refine ⟨(move_lower A B G hA h₀ hb ht).le, ?_⟩
  simpa only [inv_inv] using (move_lower A B⁻¹ G hA h₀ (G.inv_mem hb) ht).le

def Nonelliptic : Prop :=
  cusp ∈ G ∧ (-1 : SL(2, ℝ)) ∈ G ∧ ∀ X ∈ G, 2 ≤ |tr X|

lemma pair_of_wall (hg : Nonelliptic G) (hA : Wall A G) (h₀ : 0 < A 1 0)
    (ha : A ∈ G) (hb : B ∈ G) (hne : ¬ Commute A B) : WallPair A B :=
  ⟨avoids_of_wall A B G hA h₀ hb hg.1, translated_product A B G hA hb hne,
    hg.2.2 _ (G.mul_mem ha hb), hg.2.2 _ (G.mul_mem ha (G.inv_mem hb))⟩

lemma shifted_mem (hg : Nonelliptic G) (ha : A ∈ G) (n : ℤ) : shift A n ∈ G :=
  G.mul_mem (G.mul_mem (G.zpow_mem hg.1 n) ha) (G.inv_mem (G.zpow_mem hg.1 n))

lemma shifted_wall (hg : Nonelliptic G) (hA : Wall A G) (n : ℤ) : Wall (shift A n) G := by
  simpa only [inv_inv, shift] using
    move_wall A (cusp ^ n)⁻¹ G hA (G.inv_mem (G.zpow_mem hg.1 n))

lemma partner_mem (hg : Nonelliptic G) (ha : A ∈ G) : partner A ∈ G := by
  simpa [partner] using G.mul_mem hg.2.1 (G.inv_mem (G.mul_mem ha hg.1))

theorem alternatives (hg : Nonelliptic G) (ha : A ∈ G) (hb : B ∈ G)
    (hw : Wall A G) (hw' : Wall B G) (hA : Short A) (hB : Short B) (ho : tr B ≤ tr A) :
    (∃ n : ℤ, Commute A (shift B n)) ∨ (∃ m : ℤ, Commute A (shift (partner B) m)) := by
  by_contra! h
  obtain ⟨n, m, hnm⟩ := neighbors A B hB.1
  have hn := shift_short B n hB
  have hnb := shifted_mem B G hg hb n
  have hm := shifted_mem _ G hg (partner_mem B G hg hb) m
  refine incompatible A _ _ hA hn ?_ (pair_of_wall A _ G hg hw hA.1 ha hnb (h.1 n))
    (avoids_of_wall _ A G (shifted_wall B G hg hw' n) hn.1 ha hg.1)
    (pair_of_wall A _ G hg hw hA.1 ha hm (h.2 m)) ?_ ?_ hnm
  · rwa [shift_trace]
  · rw [shift_lower, shift_lower, partner_lower]
  · rw [shift_trace, shift_lower, shift_trace, partner_trace]

lemma lower_ne (hg : Nonelliptic G) (h : Wall A G) (ha : 2 < tr A) : A 1 0 ≠ 0 := by
  obtain ⟨K, hK, hk⟩ := h
  let D := inWall K A
  have hd : D 0 0 * D 1 1 = 1 := by
    have h₀ := D.property
    rw [Matrix.det_fin_two, show D 0 1 = 0 from hK.1, zero_mul, sub_zero] at h₀
    exact h₀
  have hl : 2 < D 0 0 + D 1 1 := by
    have ht := (trace_inWall A K).symm ▸ ha
    simpa only [tr, Matrix.trace_fin_two] using ht
  have hn : D 0 0 - D 1 1 ≠ 0 := by
    intro he
    nlinarith
  have ht := cusp_action K (hk _ hg.1)
  rw [lower_entry A K hK]
  exact mul_ne_zero hn (ne_of_lt (by linarith))

lemma cusp_not_commute (h : A 1 0 ≠ 0) : ¬ Commute A cusp := by
  intro he
  have ht := congrArg (fun X : SL(2, ℝ) => X 0 0) he.eq
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at ht
  simp [cusp, unipotent] at ht
  exact h (by linarith)

lemma cusp_trace : tr (A * cusp) = tr A - A 1 0 := by
  simp only [tr, Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two]
  simp [cusp, unipotent]
  ring

lemma short_of_trace (hg : Nonelliptic G) (h : Wall A G) (ha : A ∈ G)
    (ht : 2 < tr A) (hu : |tr (A * cusp)| ≤ tr A) : Short A := by
  have hc : tr cusp = 2 := by norm_num [cusp, unipotent, tr, Matrix.trace_fin_two]
  have hn := lower_ne A G hg h ht
  have hs := translated_product A cusp G h hg.1 (cusp_not_commute A hn)
  have hi := hg.2.2 _ (G.mul_mem ha (G.inv_mem hg.1))
  have hq := hg.2.2 _ (G.mul_mem ha hg.1)
  rw [cusp_trace] at hu
  have hp : 0 < A 1 0 := lt_of_le_of_ne (by linarith [(abs_le.mp hu).2]) hn.symm
  have hr : 0 ≤ tr (A * cusp⁻¹) := by
    have e := trace_sum A cusp
    rw [hc, cusp_trace] at e
    linarith
  have hv := negative_of_product A cusp ht hc.ge (hc.le.trans ht.le) hs hq hi hr
  rw [cusp_trace] at hv
  exact ⟨hp, ht, by linarith, by linarith [(abs_le.mp hu).1]⟩

lemma inv_wall (h : Wall A G) : Wall A⁻¹ G := by
  obtain ⟨K, hK, hk⟩ := h
  refine ⟨K, ?_, hk⟩
  rw [inv_inWall]
  simp [Diag, Matrix.adjugate_fin_two, hK.1, hK.2]

lemma neg_wall (h : Wall A G) : Wall (-A) G := by
  obtain ⟨K, hK, hk⟩ := h
  refine ⟨K, ?_, hk⟩
  rw [show inWall K (-A) = -inWall K A by simp [inWall]]
  simp [Diag, hK.1, hK.2]

def changeFrame (K : SL(2, ℝ)) : Subgroup SL(2, ℝ) :=
  G.comap (MulAut.conj K).toMonoidHom

lemma frame_mem (K : SL(2, ℝ)) (ha : A ∈ G) : inWall K A ∈ changeFrame G K := by
  change K * inWall K A * K⁻¹ ∈ G
  simpa [inWall, mul_assoc] using ha

lemma frame_wall (K : SL(2, ℝ)) (h : Wall A G) : Wall (inWall K A) (changeFrame G K) := by
  obtain ⟨Q, hQ, hq⟩ := h
  refine ⟨K⁻¹ * Q, ?_, ?_⟩
  · rw [show inWall (K⁻¹ * Q) (inWall K A) = inWall Q A by unfold inWall; group]
    exact hQ
  intro X hX
  rw [show inWall (K⁻¹ * Q) X = inWall Q (K * X * K⁻¹) by unfold inWall; group]
  exact hq _ hX

def signed : Subgroup SL(2, ℝ) where
  carrier := {X | X ∈ G ∨ -X ∈ G}
  one_mem' := Or.inl (G.one_mem)
  mul_mem' := by
    rintro X Y (hx|hx) (hy|hy)
    · exact Or.inl (G.mul_mem hx hy)
    · exact Or.inr (by simpa using G.mul_mem hx hy)
    · exact Or.inr (by simpa using G.mul_mem hx hy)
    · exact Or.inl (by simpa using G.mul_mem hx hy)
  inv_mem' := by
    rintro X (hx|hx)
    · exact Or.inl (G.inv_mem hx)
    · exact Or.inr (by simpa using G.inv_mem hx)

lemma mem_signed (ha : A ∈ G) : A ∈ signed G := Or.inl ha

lemma neg_mem_signed (ha : A ∈ G) : -A ∈ signed G :=
  Or.inr (show - -A ∈ G by simpa using ha)

lemma action_neg (ha : Action A) : Action (-A) := by
  rcases ha with h|h|h
  · exact Or.inl (by simp [Diag, h.1, h.2])
  · exact Or.inr (Or.inr (by simpa using h))
  exact Or.inr (Or.inl h)

lemma action_signed (K : SL(2, ℝ)) (h : ∀ X : G, Action (inWall K X.val)) :
    ∀ X ∈ signed G, Action (inWall K X) := by
  rintro X (hx|hx)
  · exact h ⟨X, hx⟩
  have h' := action_neg _ (h ⟨-X, hx⟩)
  simpa [inWall] using h'

lemma frame_nonelliptic (K : SL(2, ℝ))
    (hg : ∀ X ∈ G, 2 ≤ |tr X|) (ht : cusp ∈ changeFrame (signed G) K) :
    Nonelliptic (changeFrame (signed G) K) := by
  refine ⟨ht, ?_, ?_⟩
  · change K * (-1) * K⁻¹ ∈ signed G
    simpa using neg_mem_signed _ G G.one_mem
  intro X hX
  change K * X * K⁻¹ ∈ G ∨ -(K * X * K⁻¹) ∈ G at hX
  have he : tr (K * X * K⁻¹) = tr X := by
    simpa only [inWall, inv_inv] using trace_inWall X K⁻¹
  rcases hX with h|h
  · simpa only [he] using hg _ h
  have hh := hg _ h
  rw [show tr (-(K * X * K⁻¹)) = - tr (K * X * K⁻¹) by simp [tr], abs_neg, he] at hh
  exact hh

open scoped UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.ConvexDomain

lemma diag_same {x : ℝ} (ha : same A (diagonal x)) : Diag A := by
  rcases ha with h|h <;> rw [h] <;>
    simp [Diag, WP.Geometry.HyperbolicCollar.diagonal_val]

lemma action_of_period {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
    [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U) (hv : GeodesicallyConvex U)
    (hb : LocallyGeodesicBoundary U) {x : ℝ} (hx : period o ho i G x) :
    ∀ X : G, Action (inWall (wallFrame U o ho i) X.val) := by
  intro X
  change Action (matrix o ho i X)
  by_cases h : move hG X i = i
  · obtain ⟨_, hdiag⟩ := fix_shift hG o ho i hx X h
    exact Or.inl (diag_same _ hdiag)
  obtain ⟨Y, he, hy⟩ := matrix_aligned hG o ho i hc hv hb hx X (Ne.symm h)
  rcases he with he|he
  · rw [he]
    exact Or.inr (Or.inl hy)
  rw [he]
  exact action_neg _ (Or.inr (Or.inl hy))

open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.V5.Spectral.QuotientConjugacyProof

/-- Positive labelled axes in the mixed holonomy slice are actual walls,
including when the same surface has cusp ends. -/
theorem native_boundary {R : CofiniteSurfaceGroup} {n : ℕ}
    {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (ρ : BorderedWP.MarkedRepresentation P L) (l : SL2Lift (Deck (BorderedWP.markedImage ρ)))
    (i : Fin n) (hi : 0 < L i) :
    Wall ((mixedFrickeNativeDeckEquiv ρ l) (P.generator i)).val (signed l.group) := by
  let Γ := BorderedWP.markedImage ρ
  let _ : DiscreteTopology (Deck Γ) := Γ.property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨o, ho⟩ := ρ.property.core_interior_nonempty
  let W := cuffWall ρ i hi
  let δ := mixedFrickeNativeDeckEquiv ρ l
  let H := core_invariant (Deck Γ) l
  have hp := actual_period ρ l o ho i hi
  have he : move H (δ (P.generator i)) W = W :=
    wall_translate ρ l (a := P.generator i) (b := P.generator i)
      (d := P.generator i) (j := W) (k := W) rfl rfl (by group)
  obtain ⟨_, hm⟩ := fix_shift H o ho W hp _ he
  exact ⟨wallFrame _ o ho W, diag_same _ hm, action_signed _ _
    (action_of_period _ H o ho W (coreDomain_closed (Deck Γ))
      (coreDomain_convex (Deck Γ)) (actual_boundary ρ) hp)⟩

end WP.V5.GenuineChildCut.CuspTrace
end
