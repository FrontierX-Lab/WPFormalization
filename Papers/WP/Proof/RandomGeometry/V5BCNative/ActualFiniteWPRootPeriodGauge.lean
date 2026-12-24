import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPLastTerminalRecovery
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Normalize two original marked parabolics simultaneously. The artificial
root translation has width one and the original marked origin has pole zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups Topology
open Matrix Filter
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common WP.V5.Brownian.BC.Geometry

local notation "Lower" => actualFiniteWPLowerUnipotent

private def rootGaugeEntries (A : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  let v := Real.sqrt (A 0 1)
  !![v,0;(A 1 1-1)/v,v⁻¹]

/-- The smooth unit-width frame at the original positive artificial root fold. -/
def actualFiniteWPRootUnitGauge (A : SL(2, ℝ)) : SL(2, ℝ) :=
  if h : 0 < A 0 1 then
    ⟨rootGaugeEntries A,by
      have hv : Real.sqrt (A 0 1) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
      simp [rootGaugeEntries,Matrix.det_fin_two,hv]⟩
  else 1

private theorem rootGauge_entries (A : SL(2, ℝ)) (h : 0 < A 0 1) :
    (actualFiniteWPRootUnitGauge A).val = rootGaugeEntries A := by
  simp only [actualFiniteWPRootUnitGauge,dite_eq_left h]

/-- The root normalization is the identity at the actual root fold. -/
theorem actual_finite_wp_root_unit_gauge_at_fold :
    actualFiniteWPRootUnitGauge leafTranslationSL = 1 := by
  have hb : 0 < leafTranslationSL 0 1 := by norm_num [leafTranslationSL]
  apply Subtype.ext
  rw [rootGauge_entries _ hb]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rootGaugeEntries,leafTranslationSL,Matrix.one_apply]

/-- This root frame conjugates the original positive trace lift to the literal
artificial root fold, with no residual rescaling. -/
theorem actual_finite_wp_root_unit_gauge_conjugates (A : SL(2, ℝ))
    (hTr : Matrix.trace A.val = 2) (hb : 0 < A 0 1) :
    let Q := actualFiniteWPRootUnitGauge A
    Q⁻¹ * A * Q = leafTranslationSL := by
  intro Q
  let v := Real.sqrt (A 0 1)
  have hv : v ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hSq : v^2 = A 0 1 := Real.sq_sqrt hb.le
  have hTrace : A 0 0 + A 1 1 = 2 := by simpa only [Matrix.trace_fin_two] using hTr
  have hDet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 :=
    (Matrix.det_fin_two A.val).symm.trans A.det_coe
  have h00 : A 0 0 * v + A 0 1 * ((A 1 1 - 1) / v) = v := by
    field_simp [hv]
    rw [←hSq]
    linear_combination v^2*hTrace
  have h01 : A 0 1 * v⁻¹ = v := by
    rw [←hSq,pow_two,mul_assoc,mul_inv_cancel₀ hv,mul_one]
  have h10 : A 1 0 * v + A 1 1 * ((A 1 1 - 1) / v) = (A 1 1 - 1) / v := by
    field_simp [hv]
    have hd : A 0 0 = 2 - A 1 1 := by linarith only [hTrace]
    rw [hd] at hDet
    linear_combination -hDet + A 1 0 * hSq
  have h11 : A 1 1 * v⁻¹ = (A 1 1 - 1) / v + v⁻¹ := by ring
  have hMul : A * Q = Q * leafTranslationSL := by
    apply Subtype.ext
    have hQ : Q.val = rootGaugeEntries A := rootGauge_entries A hb
    simp only [Matrix.SpecialLinearGroup.coe_mul,hQ]
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [rootGaugeEntries,leafTranslationSL,Matrix.mul_apply,Fin.sum_univ_two,v] using h00
    · simpa [rootGaugeEntries,leafTranslationSL,Matrix.mul_apply,Fin.sum_univ_two,v] using h01
    · simpa [rootGaugeEntries,leafTranslationSL,Matrix.mul_apply,Fin.sum_univ_two,v] using h10
    · simpa [rootGaugeEntries,leafTranslationSL,Matrix.mul_apply,Fin.sum_univ_two,v] using h11
  rw [mul_assoc,hMul,←mul_assoc,inv_mul_cancel,one_mul]

private def periodPole (C : SL(2, ℝ)) : ℝ := (C 0 0-1) / C 1 0

/-- Translated into its exact finite pole, the trace-two period becomes the
literal lower unipotent with the original lower-left entry. -/
theorem actual_finite_wp_period_translate_pole (C : SL(2, ℝ))
    (hTr : Matrix.trace C.val = 2) (hc : C 1 0 ≠ 0) :
    (unipotent (periodPole C))⁻¹ * C * unipotent (periodPole C) = Lower (C 1 0) := by
  let q := periodPole C
  have hPole : q * C 1 0 = C 0 0 - 1 := div_mul_cancel₀ _ hc
  have hTrace : C 0 0 + C 1 1 = 2 := by simpa only [Matrix.trace_fin_two] using hTr
  have hDet : C 0 0 * C 1 1 - C 0 1 * C 1 0 = 1 :=
    (Matrix.det_fin_two C.val).symm.trans C.det_coe
  have hOff : C 0 0 * q + C 0 1 = q := by
    apply (mul_right_cancel₀ hc)
    rw [add_mul,mul_assoc,hPole]
    have hd : C 1 1 = 2 - C 0 0 := by linarith only [hTrace]
    rw [hd] at hDet
    nlinarith only [hDet]
  have hEq : C * unipotent q = unipotent q * Lower (C 1 0) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.SpecialLinearGroup.coe_mul,unipotent,actualFiniteWPLowerUnipotent,
        Matrix.mul_apply,Fin.sum_univ_two] using (by linarith only [hPole] : C 0 0 = 1 + q * C 1 0)
    · simpa [Matrix.SpecialLinearGroup.coe_mul,unipotent,actualFiniteWPLowerUnipotent,
        Matrix.mul_apply,Fin.sum_univ_two] using hOff
    · simp [Matrix.SpecialLinearGroup.coe_mul,unipotent,actualFiniteWPLowerUnipotent,
        Matrix.mul_apply,Fin.sum_univ_two]
    · simp [Matrix.SpecialLinearGroup.coe_mul,unipotent,actualFiniteWPLowerUnipotent,
        Matrix.mul_apply,Fin.sum_univ_two]
      linarith only [hPole,hTrace,mul_comm (C 1 0) q]
  change (unipotent q)⁻¹ * C * unipotent q = _
  rw [mul_assoc,hEq,←mul_assoc,inv_mul_cancel,one_mul]

/-- The actual simultaneous normalized gauge. The second matrix is the
positive-trace lift of the signed original period. -/
def actualFiniteWPRootPeriodGauge (A D : SL(2, ℝ)) : SL(2, ℝ) :=
  let Q := actualFiniteWPRootUnitGauge A
  Q * unipotent (periodPole (Q⁻¹ * D * Q))

/-- The simultaneous root and origin gauge leaves the marked base plane untouched. -/
theorem actual_finite_wp_root_period_gauge_at_base (t : ℝ) :
    actualFiniteWPRootPeriodGauge leafTranslationSL (Lower t) = 1 := by
  have h0 : unipotent 0 = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [unipotent,Matrix.one_apply]
  simp [actualFiniteWPRootPeriodGauge,actual_finite_wp_root_unit_gauge_at_fold,periodPole,
    actualFiniteWPLowerUnipotent,h0]

/-- The simultaneous gauge preserves the literal positive artificial root fold. -/
theorem actual_finite_wp_root_period_gauge_root (A D : SL(2, ℝ))
    (hTr : Matrix.trace A.val = 2) (hb : 0 < A 0 1) :
    let Q := actualFiniteWPRootPeriodGauge A D
    Q⁻¹ * A * Q = leafTranslationSL := by
  intro Q
  let M := actualFiniteWPRootUnitGauge A
  let u := periodPole (M⁻¹ * D * M)
  have hM := actual_finite_wp_root_unit_gauge_conjugates A hTr hb
  change (M * unipotent u)⁻¹ * A * (M * unipotent u) = _
  rw [_root_.mul_inv_rev,show (unipotent u)⁻¹ * M⁻¹ * A * (M * unipotent u) =
    (unipotent u)⁻¹ * (M⁻¹ * A * M) * unipotent u by group,hM]
  have hComm : Commute leafTranslationSL (unipotent u) := by
    change leafTranslationSL * unipotent u = unipotent u * leafTranslationSL
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [leafTranslationSL,unipotent,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
        Fin.sum_univ_two,add_comm]
  rw [mul_assoc,hComm.eq,←mul_assoc,inv_mul_cancel,one_mul]

/-- The same gauge simultaneously gives the physical original origin pole zero. -/
theorem actual_finite_wp_root_period_gauge_period (A D : SL(2, ℝ))
    (hTr : Matrix.trace D.val = 2)
    (hC : let M := actualFiniteWPRootUnitGauge A; (M⁻¹ * D * M) 1 0 ≠ 0) :
    let Q := actualFiniteWPRootPeriodGauge A D
    Q⁻¹ * D * Q = Lower (((actualFiniteWPRootUnitGauge A)⁻¹ * D *
      actualFiniteWPRootUnitGauge A) 1 0) := by
  intro Q
  let M := actualFiniteWPRootUnitGauge A
  let C := M⁻¹ * D * M
  let u := periodPole C
  have hT : Matrix.trace C.val = 2 := by
    rw [show C = M⁻¹ * D * (M⁻¹)⁻¹ by rw [inv_inv],
      WP.Geometry.HyperbolicModel.Axial.trace_conjugate,hTr]
  change (M * unipotent u)⁻¹ * D * (M * unipotent u) = Lower (C 1 0)
  rw [_root_.mul_inv_rev,show (unipotent u)⁻¹ * M⁻¹ * D * (M * unipotent u) =
    (unipotent u)⁻¹ * C * unipotent u by dsimp only [C]; group]
  exact actual_finite_wp_period_translate_pole C hT hC

private theorem continuous_matrix_entry (i j : Fin 2) : Continuous (fun M : SL(2, ℝ) => M i j) := by
  fun_prop

/-- The unit-width root normalization is continuous through every original
positive root fold. -/
theorem continuousAt_actual_finite_wp_root_unit_gauge {A : SL(2, ℝ)} (hb : 0 < A 0 1) :
    ContinuousAt actualFiniteWPRootUnitGauge A := by
  have hE (i j : Fin 2) := (continuous_matrix_entry i j).continuousAt (x := A)
  have hNear := continuousAt_const.eventually_lt (hE 0 1) hb
  have hV : ContinuousAt (fun M : SL(2, ℝ) => Real.sqrt (M 0 1)) A :=
    Real.continuous_sqrt.continuousAt.comp' (hE 0 1)
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  have hR : ContinuousAt rootGaugeEntries A := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact hV
    · exact continuousAt_const
    · exact ((hE 1 1).sub continuousAt_const).div hV (Real.sqrt_pos.mpr hb).ne'
    · exact hV.inv₀ (Real.sqrt_pos.mpr hb).ne'
  exact hR.congr (hNear.mono fun M hM => (rootGauge_entries M hM).symm)

private theorem continuous_upper_unit_shift : Continuous unipotent := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const
  · exact continuous_const

/-- The original simultaneous root-period normalization is continuous along
nearby marked words, through both exact independent parabolic endpoint conditions. -/
theorem continuousAt_actual_finite_wp_root_period_gauge {X : Type*} [TopologicalSpace X]
    {A D : X → SL(2, ℝ)} {x : X} (hA : ContinuousAt A x) (hD : ContinuousAt D x)
    (hb : 0 < A x 0 1)
    (hc : let M := actualFiniteWPRootUnitGauge (A x); (M⁻¹ * D x * M) 1 0 ≠ 0) :
    ContinuousAt (fun t => actualFiniteWPRootPeriodGauge (A t) (D t)) x := by
  let M (t : X) := actualFiniteWPRootUnitGauge (A t)
  let C (t : X) := (M t)⁻¹ * D t * M t
  have hM : ContinuousAt M x := (continuousAt_actual_finite_wp_root_unit_gauge hb).comp' hA
  have hC : ContinuousAt C x := (hM.inv.mul hD).mul hM
  have hE (i j : Fin 2) : ContinuousAt (fun t => C t i j) x :=
    (continuous_matrix_entry i j).continuousAt.comp' hC
  have hPole : ContinuousAt (fun t => periodPole (C t)) x :=
    ((hE 0 0).sub continuousAt_const).div (hE 1 0) hc
  exact hM.mul (continuous_upper_unit_shift.continuousAt.comp' hPole)

end WP.V5.Brownian.BC.FiniteForestGeometry
