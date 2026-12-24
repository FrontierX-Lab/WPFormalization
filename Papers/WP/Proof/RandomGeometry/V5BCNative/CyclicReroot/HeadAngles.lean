import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicReroot.Boundary
import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.CutDefinitions
import Mathlib.MeasureTheory.Group.Prod

/-! Literal cyclic rotation of the cubic Euclidean lambda-angle triple:
(pi-a-b,a,b) becomes (a,b,pi-a-b). This is the local coordinate/Jacobian
building block, not the global cut-blob reroot or native-law identification. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry

def rotateAngles (ab : ℝ × ℝ) : ℝ × ℝ := (ab.2,Real.pi-ab.1-ab.2)
def inverseAngles (ab : ℝ × ℝ) : ℝ × ℝ := (Real.pi-ab.1-ab.2,ab.1)

theorem inverse_rotateAngles (ab : ℝ × ℝ) : inverseAngles (rotateAngles ab) = ab := by
  apply Prod.ext <;> dsimp [rotateAngles,inverseAngles] <;> ring

theorem rotate_inverseAngles (ab : ℝ × ℝ) : rotateAngles (inverseAngles ab) = ab := by
  apply Prod.ext <;> dsimp [rotateAngles,inverseAngles] <;> ring

theorem rotateAngles_thrice (ab : ℝ × ℝ) : rotateAngles (rotateAngles (rotateAngles ab)) = ab := by
  apply Prod.ext <;> dsimp [rotateAngles] <;> ring

theorem continuous_rotateAngles : Continuous rotateAngles := by
  unfold rotateAngles
  fun_prop

theorem continuous_inverseAngles : Continuous inverseAngles := by
  unfold inverseAngles
  fun_prop

def angleEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toEquiv := ⟨rotateAngles,inverseAngles,inverse_rotateAngles,rotate_inverseAngles⟩
  measurable_toFun := continuous_rotateAngles.measurable
  measurable_invFun := continuous_inverseAngles.measurable

def positiveAngleTriangle : Set (ℝ × ℝ) := {ab | 0<ab.1 ∧ 0<ab.2 ∧ ab.1+ab.2<Real.pi}

theorem rotateAngles_positive_iff (ab : ℝ × ℝ) :
    rotateAngles ab ∈ positiveAngleTriangle ↔ ab ∈ positiveAngleTriangle := by
  dsimp [rotateAngles,positiveAngleTriangle]
  constructor <;> rintro ⟨h1,h2,h3⟩ <;> constructor
  all_goals first | (constructor <;> linarith) | linarith

theorem rotateAngles_measurePreserving :
    MeasurePreserving rotateAngles (volume : Measure (ℝ × ℝ)) volume := by
  have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) Real.pi)).comp
      (measurePreserving_prod_add_swap (volume : Measure ℝ) (volume : Measure ℝ))
  convert h using 1
  funext ab
  apply Prod.ext <;> dsimp [rotateAngles] <;> ring

theorem rotateAngles_lambda_cycle (ab : ℝ × ℝ) (hab : ab ∈ positiveAngleTriangle) (j : Fin 3) :
    headLambdas (rotateAngles ab) j = headLambdas ab (j+1) / headLambdas ab 1 := by
  rcases hab with ⟨ha,hb,hs⟩
  have hA : Real.sin ab.1 ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ha (by linarith))
  have hS : Real.sin (ab.1+ab.2) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) hs)
  have hsum : Real.sin (ab.2+(Real.pi-ab.1-ab.2)) = Real.sin ab.1 := by
    rw [show ab.2+(Real.pi-ab.1-ab.2) = Real.pi-ab.1 by ring,Real.sin_pi_sub]
  have hlast : Real.sin (Real.pi-ab.1-ab.2) = Real.sin (ab.1+ab.2) := by
    rw [show Real.pi-ab.1-ab.2 = Real.pi-(ab.1+ab.2) by ring,Real.sin_pi_sub]
  fin_cases j
  · change 1 = (Real.sin ab.1 / Real.sin (ab.1+ab.2)) / (Real.sin ab.1 / Real.sin (ab.1+ab.2))
    rw [div_self (div_ne_zero hA hS)]
  · change Real.sin ab.2 / Real.sin (ab.2+(Real.pi-ab.1-ab.2)) =
      (Real.sin ab.2 / Real.sin (ab.1+ab.2)) / (Real.sin ab.1 / Real.sin (ab.1+ab.2))
    rw [hsum]
    field_simp
  · change Real.sin (Real.pi-ab.1-ab.2) / Real.sin (ab.2+(Real.pi-ab.1-ab.2)) =
      1 / (Real.sin ab.1 / Real.sin (ab.1+ab.2))
    rw [hsum,hlast]
    field_simp

end WP.V5.Brownian.BC.CyclicReroot
