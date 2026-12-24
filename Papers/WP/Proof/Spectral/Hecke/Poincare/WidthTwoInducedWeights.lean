import Papers.WP.Proof.Spectral.Hecke.Poincare.WidthTwoPrefixCode

/-! Arbitrarily fine, length-conserving induced intervals at width two
produce finite divergent word families. The same finite families persist
when the width increases slightly. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Filter Set
open scoped Topology

namespace WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving

def widthTwoLength (bs : List CuspRunBlock) : ℝ :=
  coneIntervalLength (coneWord 2 (flattenBlocks bs))

private theorem widthTwoLength_pos (bs : List CuspRunBlock) : 0 < widthTwoLength bs :=
  coneIntervalLength_pos (coneWord_positive_map (le_refl (2:ℝ)) _)

private theorem widthTwoLength_small (bs : List CuspRunBlock) :
    widthTwoLength bs ≤ ((9:ℝ)⁻¹)^bs.length := by
  have h₀ := blockWord_columns_ge bs 0
  have h₁ := blockWord_columns_ge bs 1
  have hP : 0 < (3:ℝ)^bs.length := pow_pos (by norm_num) _
  have hQ := mul_le_mul h₀ h₁ hP.le (hP.le.trans h₀)
  unfold widthTwoLength coneIntervalLength
  calc
    _ ≤ ((3:ℝ)^bs.length * 3^bs.length)⁻¹ := inv_anti₀ (mul_pos hP hP) hQ
    _ = _ := by rw [← mul_pow, ← inv_pow]; norm_num

private theorem widthTwoWeight_ge_length_pow {s : ℝ} (hs : 0 ≤ s)
    (bs : List CuspRunBlock) (hb : bs ≠ []) :
    (16:ℝ)^(-s) * widthTwoLength bs ^ s ≤ conePoincareWeight 2 s (flattenBlocks bs) := by
  let M := coneWord 2 (flattenBlocks bs)
  let c := coneColumn M 0
  let d := coneColumn M 1
  have hc : 0 < c := zero_lt_one.trans_le ((coneWord_positive_map (le_refl (2:ℝ)) _).column_ge_one 0)
  have hd : 0 < d := zero_lt_one.trans_le ((coneWord_positive_map (le_refl (2:ℝ)) _).column_ge_one 1)
  have hRatio : c ≤ 3*d ∧ d ≤ 3*c := nonempty_blockWord_column_ratio bs hb
  have hSize : wordSize 2 (flattenBlocks bs) = c+d := by
    simp only [wordSize,coneSize,coneRow,c,d,M,coneColumn]
    ring
  have hBound : (c+d)^2 ≤ 16*(c*d) := by
    have h₁ : c+d ≤ 4*c := by linarith [hRatio.2]
    have h₂ : c+d ≤ 4*d := by linarith [hRatio.1]
    nlinarith only [mul_le_mul h₁ h₂ (add_nonneg hc.le hd.le) (by positivity : 0 ≤ 4*c)]
  unfold conePoincareWeight
  change (16:ℝ)^(-s) * ((c*d)⁻¹)^s ≤ _
  rw [hSize,Real.inv_rpow (mul_nonneg hc.le hd.le),← Real.rpow_neg (mul_nonneg hc.le hd.le),
    ← Real.mul_rpow (by norm_num : 0 ≤ (16:ℝ)) (mul_nonneg hc.le hd.le),
    show -2*s=(2:ℝ)*(-s) by ring,Real.rpow_mul (add_nonneg hc.le hd.le)]
  rw [show (2:ℝ)=(↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (add_pos hc hd)) hBound (by linarith)

theorem widthTwoWeight_ge_length {s : ℝ} (hs : 0 ≤ s) (hs₁ : s < 1)
    (bs : List CuspRunBlock) (hb : bs ≠ []) :
    (16:ℝ)^(-s) * ((9:ℝ)^(1-s))^bs.length * widthTwoLength bs ≤
      conePoincareWeight 2 s (flattenBlocks bs) := by
  have hG : ((9:ℝ)^(1-s))^bs.length ≤ (widthTwoLength bs)^(s-1) := by
    have h := Real.rpow_le_rpow_of_nonpos
      (widthTwoLength_pos bs) (widthTwoLength_small bs) (by linarith : s-1 ≤ 0)
    have he : (((9:ℝ)⁻¹)^bs.length)^(s-1) = ((9:ℝ)^(1-s))^bs.length := by
      rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ ((9:ℝ)⁻¹)),
        mul_comm (bs.length:ℝ),Real.rpow_mul_natCast (by norm_num : 0 ≤ ((9:ℝ)⁻¹)),
        Real.inv_rpow (by norm_num : 0 ≤ (9:ℝ)),
        ← Real.rpow_neg (by norm_num : 0 ≤ (9:ℝ)),neg_sub]
    rwa [he] at h
  have hPow : widthTwoLength bs ^ s = widthTwoLength bs * widthTwoLength bs^(s-1) := by
    nth_rw 1 [show s=1+(s-1) by ring]
    rw [Real.rpow_add (widthTwoLength_pos bs),Real.rpow_one]
  have hMul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg (by norm_num : 0 ≤ (16:ℝ)) (-s)))
    (widthTwoLength_pos bs).le
  calc
    _ ≤ (16:ℝ)^(-s) * (widthTwoLength bs)^(s-1) * widthTwoLength bs := hMul
    _ = (16:ℝ)^(-s) * (widthTwoLength bs)^s := by rw [hPow]; ring
    _ ≤ _ := widthTwoWeight_ge_length_pow hs bs hb

#print axioms widthTwoWeight_ge_length

end WP.V5.Spectral.HeckePoincareProof
