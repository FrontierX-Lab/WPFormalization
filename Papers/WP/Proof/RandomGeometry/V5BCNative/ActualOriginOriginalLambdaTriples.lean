import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginRootedCubicCharts
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginLogLambdaBlocks
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.HeadLambdas

/-! In the original quotient, the normalized physical edge triples are
the same relative lambda triples used in the strict BC development. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Brownian.BC.CyclicReroot

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginQuotientFanCell S i

/-- The physical side lambda is the determinant of the two decorating
rows, with the endpoints in the original cyclic order. -/
def actualOriginPhysicalSideLambdas (X : Fin 3 → SL(2, ℝ)) (j : Fin 3) : ℝ :=
  actualOriginPhysicalLambda (X j) (X (j+1))

/-- All three chosen matrices are the original labelled cusp rows at the
three cyclic corners of the selected physical triangle. -/
def ActualOriginCyclicPhysicalRows (t : Cell) (k : Fin 3) (X : Fin 3 → SL(2, ℝ)) : Prop :=
  ∀ j : Fin 3, originKleinPole (X j) = actualOriginQuotientFanVertex S i t (k+j) ∧
    ∃ (l : Fin n) (g : Γ), X j = actualOriginShapeCuspRow S i l g

private theorem original_cyclic_physical_lambdas_eq {t : Cell} {k : Fin 3}
    {X Y : Fin 3 → SL(2, ℝ)} (hX : ActualOriginCyclicPhysicalRows S i t k X)
    (hY : ActualOriginCyclicPhysicalRows S i t k Y) (j : Fin 3) :
    actualOriginPhysicalSideLambdas X j = actualOriginPhysicalSideLambdas Y j := by
  have h (l : Fin 3) (A : SL(2, ℝ)) : actualOriginPhysicalLambda (X l) A =
      actualOriginPhysicalLambda (Y l) A := by
    obtain ⟨hx,x,g,hx'⟩ := hX l
    obtain ⟨hy,y,d,hy'⟩ := hY l
    rw [hx',hy']
    exact actual_origin_shape_lambda_eq_of_shared_cusp S i x y g d
      (hx' ▸ hy' ▸ hx.trans hy.symm) A
  unfold actualOriginPhysicalSideLambdas
  rw [h j,actual_origin_physical_lambda_comm (Y j),h (j+1),
    actual_origin_physical_lambda_comm (Y (j+1))]

/-- An original cubic tile has precisely the BC relative sine-law
lambda triple, for every representation of its actual decorated cusps. -/
theorem actual_origin_cubic_BC_lambda_triple
    (t : ActualOriginPositiveFanCell S i) (k : Fin 3) (X : Fin 3 → SL(2, ℝ))
    (hX : ActualOriginCyclicPhysicalRows S i (.inl t) k X) :
    ∃ d : ℝ, 0 < d ∧ ∀ j : Fin 3, actualOriginPhysicalSideLambdas X j =
      d * headLambdas (actualOriginPositiveCellAngles S i t k) j := by
  let p := actualOriginPositiveCellAngles S i t k
  let M (g : Γ) := actualOriginLabelledCuspRow S i g
  obtain ⟨a,b,c,ha,hb,hc,hD,hL,hR⟩ := actual_origin_positive_cell_lambda_ratios S i t k
  let g : Fin 3 → Γ := ![b,c,a]
  let Y (j : Fin 3) := M (g j)
  let d := actualOriginPhysicalLambda (M b) (M c)
  have hY : ActualOriginCyclicPhysicalRows S i (.inl t) k Y := by
    intro j
    refine ⟨?_,i,g j,(actual_origin_shape_cusp_row_at_origin S i (g j)).symm⟩
    fin_cases j
    · change originKleinPole (M b) = actualOriginQuotientFanVertex S i (.inl t) (k+0)
      rw [add_zero]
      exact hb
    · exact hc
    · exact ha
  refine ⟨d,hD,fun j => (original_cyclic_physical_lambdas_eq S i hX hY j).trans ?_⟩
  fin_cases j
  · change d = d * headLambdas p 0
    simp [headLambdas]
  · change actualOriginPhysicalLambda (M c) (M a) =
      d * (Real.sin p.1 / Real.sin (p.1+p.2))
    rw [mul_comm d]
    exact (div_eq_iff hD.ne').mp hL
  · change actualOriginPhysicalLambda (M a) (M b) =
      d * (Real.sin p.2 / Real.sin (p.1+p.2))
    rw [mul_comm d]
    exact (div_eq_iff hD.ne').mp hR

private theorem original_null_row_pole (M Q : SL(2, ℝ))
    (s : ℝ) (hs : 0 < s) (a : ℝ) (ha : a = -((M * Q) 1 1 / (M * Q) 1 0))
    (hPos : 0 < actualOriginPhysicalLambda M (actualOriginDecorationScaleSL s hs.ne' * Q⁻¹)) :
    originKleinPole M = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal a) := by
  have hL : actualOriginPhysicalLambda M Q⁻¹ = |(M * Q) 1 0| := by
    rw [←actual_origin_physical_lambda_right_frame M Q⁻¹ Q,inv_mul_cancel]
    norm_num [actualOriginPhysicalLambda,Matrix.SpecialLinearGroup.coe_one]
  have hNe : (M * Q) 1 0 ≠ 0 := by
    intro h
    rw [actual_origin_physical_lambda_comm M,actual_origin_physical_lambda_left_scale,
      actual_origin_physical_lambda_comm Q⁻¹,hL,h,abs_zero,mul_zero] at hPos
    · exact lt_irrefl 0 hPos
    · exact hs
  have h := originKleinPole_precompose Q (M * Q)
  rw [mul_inv_cancel_right,originPole_eq_finiteKleinIdeal _ hNe,←ha] at h
  exact h

set_option maxHeartbeats 950000 in
-- The actual retained fold uses the normalized physical rows at a dependent cusp label.
/-- An original width-one leaf has the exact constant relative BC lambda
triple, for every representation of its actual decorated cusps. -/
theorem actual_origin_folded_BC_lambda_triple
    (h : ActualOriginGenericLabelledGeometry S) (t : ActualOriginNullFanCell S i)
    (X : Fin 3 → SL(2, ℝ)) (hX : ActualOriginCyclicPhysicalRows S i (.inr t) 0 X) :
    ∃ d : ℝ, 0 < d ∧ ∀ j : Fin 3, actualOriginPhysicalSideLambdas X j = d := by
  let j := t.1
  let Q := S.atlas.scaling (S.labels j)
  let D := 2 / (actualOriginRetainedSupportCoefficient S i j * originKleinDecoration Q⁻¹)
  let M (g : Γ) := actualOriginLabelledCuspRow S i g
  obtain ⟨g,f,hD,hg,hf,hBase,hLeft,hRight⟩ := actual_origin_folded_null_lambdas_eq S i h t
  let A := actualOriginShapeCuspRow S i j 1
  have hs : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hA : A = actualOriginDecorationScaleSL (Real.sqrt D) hs.ne' * Q⁻¹ :=
    (actual_origin_shape_cusp_row_retained_apex S i j).2
  change actualOriginPhysicalLambda (M g) (M f) = D at hBase
  have hL : actualOriginPhysicalLambda (M g) A = D := by rw [hA]; exact hLeft
  have hR : actualOriginPhysicalLambda (M f) A = D := by rw [hA]; exact hRight
  have hL' : 0 < actualOriginPhysicalLambda (M g) A := by rwa [hL]
  have hR' : 0 < actualOriginPhysicalLambda (M f) A := by rwa [hR]
  rw [hA] at hL' hR'
  let Y : Fin 3 → SL(2, ℝ) := ![M g,M f,A]
  have hY : ActualOriginCyclicPhysicalRows S i (.inr t) 0 Y := by
    intro k
    rw [zero_add]
    fin_cases k
    · change originKleinPole (M g) = _ ∧ ∃ (l : Fin n) (d : Γ), M g = _
      exact ⟨original_null_row_pole (M g) Q (Real.sqrt D) hs _ hg hL',
        i,g,(actual_origin_shape_cusp_row_at_origin S i g).symm⟩
    · change originKleinPole (M f) = _ ∧ ∃ (l : Fin n) (d : Γ), M f = _
      exact ⟨original_null_row_pole (M f) Q (Real.sqrt D) hs _ hf hR',
        i,f,(actual_origin_shape_cusp_row_at_origin S i f).symm⟩
    · refine ⟨?_,j,1,rfl⟩
      change originKleinPole A = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I
      rw [show A = actualOriginShapeCuspRow S i j 1 from rfl,actual_origin_shape_cusp_row_pole,
        actualOriginLabelledCuspRow,inv_one,Subgroup.coe_one,mul_one,
        originKleinPole_eq_actual_ideal_point,inv_inv]
  refine ⟨D,hD,fun k => (original_cyclic_physical_lambdas_eq S i hX hY k).trans ?_⟩
  fin_cases k
  · exact hBase
  · exact hR
  · exact (actual_origin_physical_lambda_comm A (M g)).trans hL

end WP.V5.Brownian.BC
