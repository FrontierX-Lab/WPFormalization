import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginCornerFrames
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalLambdaReadout
import Papers.WP.Proof.Geometry.DiscreteDiagonalStabilizer

/-! A physical change to the unit-cusp gauge scales every cubic model lambda
by the one literal origin period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar

namespace WP.V5.Brownian.BC

open WP.V5.Brownian.BC.Geometry SideDevelopment

/-- The actual back-frame row at a cubic corner in its common unit-cusp gauge. -/
def actualFiniteWPModelCuspRow (L : LambdaTriple) (S : ℝ) (j : Fin 3) : SL(2, ℝ) :=
  (sideFrameSL j * diagonal (Real.log (S * cubicOriginHeight L j)))⁻¹

private theorem positive_corner_height (L : LambdaTriple) (hL : ∀ j, 0 < L j) (j : Fin 3) :
    0 < cubicOriginHeight L j := by
  have h₀ := hL 0
  have h₁ := hL 1
  have h₂ := hL 2
  fin_cases j <;> norm_num [cubicOriginHeight,horocycleData] <;> positivity

private theorem consecutive_height_product (L : LambdaTriple) (hL : ∀ j, 0 < L j) (j : Fin 3) :
    cubicOriginHeight L j * cubicOriginHeight L (j+1) = (L j)^2 / 2 := by
  have h₀ := (hL 0).ne'
  have h₁ := (hL 1).ne'
  have h₂ := (hL 2).ne'
  have hS := Real.sqrt_ne_zero'.2 (by norm_num : 0 < (2 : ℝ))
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  fin_cases j <;>
    norm_num [cubicOriginHeight,horocycleData,Fin.add_def] <;>
    field_simp [h₀,h₁,h₂,hS] <;> nlinarith only [hs]

private theorem actual_model_cusp_row_entry (L : LambdaTriple) (S : ℝ) (hS : 0 < S)
    (hL : ∀ j, 0 < L j) (j : Fin 3) (k : Fin 2) :
    actualFiniteWPModelCuspRow L S j 1 k =
      Real.sqrt (S * cubicOriginHeight L j) * (sideFrameSL j)⁻¹ 1 k := by
  let H := S * cubicOriginHeight L j
  have hH : 0 < H := mul_pos hS (positive_corner_height L hL j)
  have hExp : Real.exp (Real.log H / 2) = Real.sqrt H := by
    have h := Real.sqrt_sq (Real.exp_pos (Real.log H / 2)).le
    rw [←Real.exp_nat_mul,show ((2 : ℕ) : ℝ) * (Real.log H / 2) = Real.log H by norm_num; ring,
      Real.exp_log hH] at h
    exact h.symm
  rw [actualFiniteWPModelCuspRow,mul_inv_rev,diagonal_inv]
  change ((diagonal (-Real.log H)).val * (sideFrameSL j)⁻¹.val) 1 k = _
  rw [diagonal_val]
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  change 0 * (sideFrameSL j)⁻¹ 0 k +
    (Real.exp (-Real.log H / 2))⁻¹ * (sideFrameSL j)⁻¹ 1 k = _
  rw [zero_mul,zero_add,neg_div,Real.exp_neg,inv_inv,hExp]

private theorem consecutive_model_corner_minor (j : Fin 3) :
    actualOriginPhysicalLambda (sideFrameSL j)⁻¹ (sideFrameSL (j+1))⁻¹ = 1 := by
  fin_cases j <;>
    norm_num [actualOriginPhysicalLambda,sideFrameSL,Fin.add_def,
      Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]

/-- The original consecutive cubic side lambda in the unit origin cusp
gauge is the exact relative lambda times the common period divided by sqrt 2. -/
theorem actual_finite_wp_model_cubic_lambda (L : LambdaTriple) (S : ℝ) (hS : 0 < S)
    (hL : ∀ j, 0 < L j) (j : Fin 3) :
    actualOriginPhysicalLambda (actualFiniteWPModelCuspRow L S j)
      (actualFiniteWPModelCuspRow L S (j+1)) = S * L j / Real.sqrt 2 := by
  let A := S * cubicOriginHeight L j
  let B := S * cubicOriginHeight L (j+1)
  have hA : 0 < A := mul_pos hS (positive_corner_height L hL j)
  have hB : 0 < B := mul_pos hS (positive_corner_height L hL (j+1))
  have hProd : A * B = (S * L j)^2 / 2 := by
    change (S * cubicOriginHeight L j) * (S * cubicOriginHeight L (j+1)) = _
    rw [show (S * cubicOriginHeight L j) * (S * cubicOriginHeight L (j+1)) =
      S^2 * (cubicOriginHeight L j * cubicOriginHeight L (j+1)) by ring,
      consecutive_height_product L hL j]
    ring
  have hNorm : Real.sqrt A * Real.sqrt B = S * L j / Real.sqrt 2 := by
    rw [←Real.sqrt_mul hA.le,hProd,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (mul_pos hS (hL j)).le]
  calc
    _ = (Real.sqrt A * Real.sqrt B) *
        actualOriginPhysicalLambda (sideFrameSL j)⁻¹ (sideFrameSL (j+1))⁻¹ := by
      unfold actualOriginPhysicalLambda
      simp only [actual_model_cusp_row_entry L S hS hL]
      have hNonneg : 0 ≤ Real.sqrt A * Real.sqrt B :=
        mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)
      rw [←abs_of_nonneg hNonneg,←abs_mul]
      congr 1
      change _ = Real.sqrt A * Real.sqrt B *
        ((sideFrameSL j)⁻¹ 1 0 * (sideFrameSL (j+1))⁻¹ 1 1 -
          (sideFrameSL j)⁻¹ 1 1 * (sideFrameSL (j+1))⁻¹ 1 0)
      dsimp [A,B]
      ring
    _ = _ := by rw [consecutive_model_corner_minor,mul_one,hNorm]

end WP.V5.Brownian.BC
