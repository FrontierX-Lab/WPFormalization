import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalPSLShear
import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Matrices

/-! The physical determinant shear and the original BC arclength reversal
are the same side transition in their respective oriented coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups
open WP.V5.Local WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.SideDevelopment

namespace WP.V5.Brownian.BC

/-- The two exact side matrices use opposite signs for the logarithmic
coordinate and represent the same SL action. -/
theorem actual_origin_shear_transition_eq_BC_reversal (s : ℝ) :
    actualOriginShearTransition s = reversalSL (-s) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [actualOriginShearTransition,reversalSL,neg_div]

/-- The BC arclength centre is the logarithm of the ratio of the two
other incident decorated edge lengths, in their exact cyclic order. -/
theorem actual_origin_BC_sideCentre_eq_log_ratio (L : LambdaTriple) (h : ∀ j, 0 < L j)
    (j : Fin 3) :
    sideCentre L j = Real.log (L (j + 1) / L (j + 2)) := by
  have hS := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
  let x := L 0
  let y := L 1
  let z := L 2
  have hx : x ≠ 0 := (h 0).ne'
  have hy : y ≠ 0 := (h 1).ne'
  have hz : z ≠ 0 := (h 2).ne'
  have hs : Real.sqrt 2 ≠ 0 := hS.ne'
  have h0 : Real.sqrt 2 * y / (x*z) ≠ 0 :=
    div_ne_zero (mul_ne_zero hs hy) (mul_ne_zero hx hz)
  have h1 : Real.sqrt 2 * z / (x*y) ≠ 0 :=
    div_ne_zero (mul_ne_zero hs hz) (mul_ne_zero hx hy)
  have h2 : y*z / (Real.sqrt 2*x) ≠ 0 :=
    div_ne_zero (mul_ne_zero hy hz) (mul_ne_zero hs hx)
  fin_cases j
  · change (Real.log (Real.sqrt 2*y/(x*z)) - Real.log (Real.sqrt 2*z/(x*y))) / 2 =
      Real.log (y/z)
    rw [←Real.log_div h0 h1]
    have he : (Real.sqrt 2*y/(x*z)) / (Real.sqrt 2*z/(x*y)) = (y/z)^2 := by
      field_simp [hx,hy,hz,hs]
    rw [he,Real.log_pow]
    ring
  · change (Real.log (Real.sqrt 2*z/(x*y)) + Real.log (y*z/(Real.sqrt 2*x))) / 2 =
      Real.log (z/x)
    rw [←Real.log_mul h1 h2]
    have he : (Real.sqrt 2*z/(x*y)) * (y*z/(Real.sqrt 2*x)) = (z/x)^2 := by
      field_simp [hx,hy,hz,hs]
    rw [he,Real.log_pow]
    ring
  · change (-Real.log (y*z/(Real.sqrt 2*x)) - Real.log (Real.sqrt 2*y/(x*z))) / 2 =
      Real.log (x/y)
    rw [show -Real.log (y*z/(Real.sqrt 2*x)) - Real.log (Real.sqrt 2*y/(x*z)) =
      -(Real.log (y*z/(Real.sqrt 2*x)) + Real.log (Real.sqrt 2*y/(x*z))) by ring,
      ←Real.log_mul h2 h0]
    have he : (y*z/(Real.sqrt 2*x)) * (Real.sqrt 2*y/(x*z)) = (y/x)^2 := by
      field_simp [hx,hy,hz,hs]
    rw [he,Real.log_pow,Real.log_div hy hx,Real.log_div hx hy]
    ring

/-- The actual two-triangle crossover is the original BC reversal when
both incident triangles are expressed by their physical side ratios. -/
theorem actual_origin_BC_reversal_of_physical_lambdas (A B C D : SL(2, ℝ))
    (hAC : originKleinPole A ≠ originKleinPole C) (hBC : originKleinPole B ≠ originKleinPole C)
    (hBD : originKleinPole B ≠ originKleinPole D) (hAD : originKleinPole A ≠ originKleinPole D)
    (L M : LambdaTriple) (hL : ∀ j, 0 < L j) (hM : ∀ j, 0 < M j)
    (j k : Fin 3) (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hA : actualOriginPhysicalLambda A C = r * L (j + 2))
    (hB : actualOriginPhysicalLambda B C = r * L (j + 1))
    (hC : actualOriginPhysicalLambda B D = s * M (k + 2))
    (hD : actualOriginPhysicalLambda A D = s * M (k + 1)) :
    actualOriginShearTransition (actualOriginPhysicalShear A B C D) =
      reversalSL (sideCentre L j + sideCentre M k) := by
  rw [actual_origin_shear_transition_eq_BC_reversal]
  congr 1
  rw [actual_origin_physical_shear_eq_two_log_ratios A B C D hAC hBC hBD hAD,hA,hB,hC,hD,
    mul_div_mul_left _ _ hr.ne',mul_div_mul_left _ _ hs.ne',
    actual_origin_BC_sideCentre_eq_log_ratio L hL,
    actual_origin_BC_sideCentre_eq_log_ratio M hM,
    Real.log_div (hL _).ne' (hL _).ne',Real.log_div (hL _).ne' (hL _).ne',
    Real.log_div (hM _).ne' (hM _).ne',Real.log_div (hM _).ne' (hM _).ne']
  ring

/-- On the original normalized ideal triangle the BC side indexing is
the corresponding power of the actual cyclic physical turn, in PSL. -/
theorem actual_origin_BC_side_frame_eq_physical_turn (j : Fin 3) :
    sideFrame j = (QuotientGroup.mk (actualOriginIdealCyclicTurn ^ (j.val+1)) : PSL2) := by
  have h2 : actualOriginIdealCyclicTurn ^ 2 = -sideFrameSL 1 := by
    rw [pow_two]
    apply Subtype.ext
    let T := actualOriginIdealCyclicTurn
    change (↑(T * T) : Matrix (Fin 2) (Fin 2) ℝ) = ↑(-sideFrameSL 1)
    rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_neg]
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num
      [T,actualOriginIdealCyclicTurn,sideFrameSL,Matrix.mul_apply,Fin.sum_univ_two]
  have h3 : actualOriginIdealCyclicTurn ^ 3 = -(1 : SL(2, ℝ)) := by
    rw [show (3 : ℕ) = 2+1 by rfl,pow_succ,h2]
    apply Subtype.ext
    change (↑(-sideFrameSL 1 * actualOriginIdealCyclicTurn) : Matrix (Fin 2) (Fin 2) ℝ) =
      ↑(-(1 : SL(2, ℝ)))
    rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_neg,
      Matrix.SpecialLinearGroup.coe_neg]
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num
      [actualOriginIdealCyclicTurn,sideFrameSL,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.SpecialLinearGroup.coe_one]
  fin_cases j
  · change sideFrame 0 = (QuotientGroup.mk (actualOriginIdealCyclicTurn^1) : PSL2)
    simp only [pow_one,sideFrame,sideFrameSL,ite_true]
    rfl
  · change (QuotientGroup.mk (sideFrameSL 1) : PSL2) =
      QuotientGroup.mk (actualOriginIdealCyclicTurn^2)
    rw [h2,projective_class_neg_eq]
  · change (QuotientGroup.mk (sideFrameSL 2) : PSL2) =
      QuotientGroup.mk (actualOriginIdealCyclicTurn^3)
    rw [h3,projective_class_neg_eq]
    rfl

end WP.V5.Brownian.BC
