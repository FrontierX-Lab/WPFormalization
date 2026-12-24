import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginCubicLambdaRatios
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginOrientedSideInvolution

/-! Each local coordinate of the rooted original quotient can be read
from the actual site heights and physical lambdas in the same tile. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.EuclideanConvexFan
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "P" => S.atlas.scaling (S.labels i)

private theorem actual_origin_cyclic_corner_frame_exists
    (t : ActualOriginQuotientFanCell S i) (k : Fin 3) :
    ∃ Q : SL(2, ℝ),
      let v := actualOriginQuotientFanVertex S i t
      let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
      K (finiteKleinIdeal 0) = v k ∧ K (finiteKleinIdeal 1) = v (k+1) ∧ K Complex.I = v (k+2) := by
  let v := actualOriginQuotientFanVertex S i t
  have hv := actual_origin_lifted_fan_vertex_geometry S i (t,1)
  simp only [actual_origin_lifted_base_vertex_eq] at hv
  have hOrder : 0 < orient (v (k+2)) (v k) (v (k+1)) := by
    fin_cases k
    · exact (orient_cyclic (v 2) (v 0) (v 1)).symm ▸ hv.2
    · exact hv.2
    · exact (orient_cyclic (v 0) (v 1) (v 2)) ▸ hv.2
  obtain ⟨Q,hQ⟩ := actual_origin_oriented_ideal_frame_exists _ _ _ (hv.1 _) (hv.1 _) (hv.1 _) hOrder
  exact ⟨Q,hQ.2.1,hQ.2.2,hQ.1⟩

/-- The actual standardized chart whose side zero is the incoming
directed side of the original cell. -/
def actualOriginCyclicCornerFrame (t : ActualOriginQuotientFanCell S i) (k : Fin 3) : SL(2, ℝ) :=
  (actual_origin_cyclic_corner_frame_exists S i t k).choose

/-- The standardized chart reads the three actual original corners in order. -/
theorem actual_origin_cyclic_corner_frame_spec (t : ActualOriginQuotientFanCell S i) (k : Fin 3) :
    let v := actualOriginQuotientFanVertex S i t
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (actualOriginCyclicCornerFrame S i t k))
    K (finiteKleinIdeal 0) = v k ∧ K (finiteKleinIdeal 1) = v (k+1) ∧ K Complex.I = v (k+2) :=
  (actual_origin_cyclic_corner_frame_exists S i t k).choose_spec

private theorem actual_origin_cubic_lower_right_finite (M : SL(2, ℝ)) (x : ℝ)
    (h : originKleinPole M = finiteKleinIdeal x) : M 1 1 = -x * M 1 0 := by
  have hM : M 1 0 ≠ 0 := by
    intro h₀
    have hD := M.det_coe
    rw [Matrix.det_fin_two,h₀,mul_zero,sub_zero] at hD
    have hD₁ := right_ne_zero_of_mul_eq_one hD
    have hI : originKleinPole M = Complex.I := by
      apply Complex.ext <;> simp [originKleinPole,h₀,div_self (pow_ne_zero 2 hD₁)]
    exact finiteKleinIdeal_ne_infty x (h.symm.trans hI)
  have hCoord (y : ℝ) :
      (finiteKleinIdeal y).re / (1 - (finiteKleinIdeal y).im) = y := by
    have hD : 0 < 1+y^2 := by positivity
    simp only [finiteKleinIdeal]
    field_simp [hD.ne']
    ring
  rw [originPole_eq_finiteKleinIdeal M hM] at h
  have he := congrArg (fun u : ℂ => u.re/(1-u.im)) h
  rw [hCoord,hCoord] at he
  have hMul := congrArg (fun y : ℝ => y * M 1 0) he
  simp only [neg_mul,div_mul_cancel₀ _ hM] at hMul
  linarith only [hMul]

/-- The two canonical cubic angles are read at the actual positive
support center in the actual incoming physical chart. -/
def actualOriginPositiveCellAngles (t : ActualOriginPositiveFanCell S i) (k : Fin 3) : ℝ × ℝ :=
  let Q := actualOriginCyclicCornerFrame S i (.inl t) k
  actualOriginCenterAngles (Q⁻¹ • actualOriginPositiveCenterLift S i t.1)

set_option maxHeartbeats 1100000 in
-- All three nearest rows are transported into the same actual chart.
/-- The genuine original positive supporting face carries the BC
angle ratios exactly, with the original physical decorated side lengths. -/
theorem actual_origin_positive_cell_lambda_ratios
    (t : ActualOriginPositiveFanCell S i) (k : Fin 3) :
    let v := actualOriginQuotientFanVertex S i (.inl t)
    let p := actualOriginPositiveCellAngles S i t k
    let M (g : Γ) := P⁻¹ * ((g⁻¹ : Γ) : SL(2, ℝ))
    ∃ a b c : Γ, originKleinPole (M a) = v (k+2) ∧ originKleinPole (M b) = v k ∧
      originKleinPole (M c) = v (k+1) ∧
      let x := actualOriginPhysicalLambda (M b) (M c)
      0 < x ∧
        actualOriginPhysicalLambda (M c) (M a) / x = Real.sin p.1 / Real.sin (p.1+p.2) ∧
        actualOriginPhysicalLambda (M a) (M b) / x = Real.sin p.2 / Real.sin (p.1+p.2) := by
  intro v p M
  let Q := actualOriginCyclicCornerFrame S i (.inl t) k
  let G := Matrix.SpecialLinearGroup.mapGL ℝ Q
  let w := actualOriginPositiveCenterLift S i t.1
  let z := Q⁻¹ • w
  have hV (j : Fin 3) : v j ∈ actualOriginNearestPoles Γ P w := by
    have hm := t.2.property.2
    fin_cases j
    · exact hm.1
    · exact hm.2.1
    · exact hm.2.2
  obtain ⟨a,ha,hA⟩ := hV (k+2)
  obtain ⟨b,hb,hB⟩ := hV k
  obtain ⟨c,hc,hC⟩ := hV (k+1)
  let A := M a*Q
  let B := M b*Q
  let C := M c*Q
  have he := actual_origin_cyclic_corner_frame_spec S i (.inl t) k
  have movePole (g : Γ) (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) 1)
      (hg : originKleinPole (M g) = kleinAction G x) : originKleinPole (M g*Q) = x := by
    rw [show M g*Q = M g*(Q⁻¹)⁻¹ by rw [inv_inv],originKleinPole_precompose,hg]
    rw [map_inv]
    exact kleinAction_inv_closedDisk G hx
  have hPa : originKleinPole A = Complex.I := movePole a _ (by simp) (ha.symm.trans he.2.2.symm)
  have hPb : originKleinPole B = finiteKleinIdeal 0 := movePole b _
    (by simpa using (finiteKleinIdeal_norm 0).le) (hb.symm.trans he.1.symm)
  have hPc : originKleinPole C = finiteKleinIdeal 1 := movePole c _
    (by simpa using (finiteKleinIdeal_norm 1).le) (hc.symm.trans he.2.1.symm)
  have hA₀ : A 1 0 = 0 := by
    by_contra hA₀
    rw [originPole_eq_finiteKleinIdeal A hA₀] at hPa
    exact finiteKleinIdeal_ne_infty _ hPa
  have hB₁ : B 1 1 = 0 := by
    have hB₁ := actual_origin_cubic_lower_right_finite B 0 hPb
    simpa only [neg_zero,zero_mul] using hB₁
  have hC₁ : C 1 1 = -C 1 0 := by
    have hC₁ := actual_origin_cubic_lower_right_finite C 1 hPc
    simpa only [neg_mul,one_mul] using hC₁
  have hInv (g : Γ) : (M g*Q) • z = M g • w := by
    change (M g*Q) • (Q⁻¹ • w) = M g • w
    rw [mul_smul,smul_inv_smul]
  have hAB : 1 / (A • z).im = 1 / (B • z).im := by
    rw [hInv a,hInv b]
    exact le_antisymm (hA b) (hB a)
  have hAC : 1 / (A • z).im = 1 / (C • z).im := by
    rw [hInv a,hInv c]
    exact le_antisymm (hA c) (hC a)
  have hRatio := actual_origin_cubic_lambda_ratios_of_equal_height A B C z hA₀ hB₁ hC₁ hAB hAC
  refine ⟨a,b,c,ha.symm,hb.symm,hc.symm,?_⟩
  have hp : actualOriginCenterAngles z = p := rfl
  simpa only [A,B,C,actual_origin_physical_lambda_right_frame,hp] using hRatio

end WP.V5.Brownian.BC
