import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSaddleRecessiveFormula

/-! The true additive exterior jumps of the divided original spectral frame
use just its second column and the decaying physical exterior phase. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix PainleveKapaevActual PainleveInfinityActual PainleveVerticalActual
open scoped Matrix.Norms.Elementwise

/-- The matrix unit which reads the second original column in a lower jump. -/
def exteriorLowerEntry : Mat2 := !![0,0;1,0]

private theorem lowerStokes_sub_one (s : ℂ) : lowerStokes s - 1 = s • exteriorLowerEntry := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerStokes,exteriorLowerEntry,Matrix.one_apply]

private theorem lowerStokes_mul_exteriorLowerEntry (s : ℂ) :
    lowerStokes s * exteriorLowerEntry = exteriorLowerEntry := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerStokes,exteriorLowerEntry,Matrix.mul_apply,Fin.sum_univ_two]

private theorem exteriorLowerEntry_mul_phase (g : ℂ) :
    exteriorLowerEntry * phaseDiagonal (-g) = Complex.exp (-g) • exteriorLowerEntry := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exteriorLowerEntry,phaseDiagonal,Matrix.mul_apply,Fin.sum_univ_two]

/-- The positively oriented upper exterior additive jump at its physical parameter. -/
def actualDividedUpperExteriorAdditiveJump (a : ℝ) (x : ℂ) (t : ℝ) : Mat2 :=
  actualDividedSaddleBranch a x (-2) (kapaevPhysicalUpperRay a t) -
    actualDividedSaddleBranch a x (-1) (kapaevPhysicalUpperRay a t)

/-- The positively oriented lower exterior additive jump at its physical parameter. -/
def actualDividedLowerExteriorAdditiveJump (a : ℝ) (x : ℂ) (t : ℝ) : Mat2 :=
  actualDividedSaddleBranch a x 2 (kapaevPhysicalLowerRay a t) -
    actualDividedSaddleBranch a x 3 (kapaevPhysicalLowerRay a t)

private theorem actual_divided_branch_sub_of_lower_jump {a : ℝ} {x z : ℂ} {k l : ℤ}
    (hz : z + 2*(a : ℂ) ≠ 0)
    (h : actualCyclicUpperFrame k x z = actualCyclicUpperFrame l x z * lowerStokes I) :
    let U := upperStokes (actualKapaevH 0 x - 4*(a : ℂ)^3)
    let R := branchGaugeInv (z + 2*(a : ℂ))
    let V := I * Complex.exp (-(kapaevG a z))
    let Y := actualDividedSaddleBranch a x k z - actualDividedSaddleBranch a x l z
    Y = V • (U * (actualCyclicUpperFrame k x z * exteriorLowerEntry) * R) ∧
      Y = V • (U * (actualCyclicUpperFrame l x z * exteriorLowerEntry) * R) := by
  let U := upperStokes (actualKapaevH 0 x - 4*(a : ℂ)^3)
  let F := actualCyclicUpperFrame k x z
  let G := actualCyclicUpperFrame l x z
  let R := branchGaugeInv (z + 2*(a : ℂ))
  let B := -Matrix.adjugate (kapaevFiveComponentBareFrame a z)
  let Y := U * F * B - U * G * B
  let V := I * Complex.exp (-(kapaevG a z))
  have hSingle : F * exteriorLowerEntry = G * exteriorLowerEntry := by
    change (actualCyclicUpperFrame k x z) * exteriorLowerEntry = _
    rw [h,mul_assoc,lowerStokes_mul_exteriorLowerEntry]
  have hDiff : F - G = I • (G * exteriorLowerEntry) := by
    calc
      F - G = G * (lowerStokes I - 1) := by
        change (actualCyclicUpperFrame k x z) - G = _
        rw [h,mul_sub,mul_one]
      _ = _ := by rw [lowerStokes_sub_one,Matrix.mul_smul]
  have hE : Y = V • (U * (G * exteriorLowerEntry) * R) := by
    have hPh : exteriorLowerEntry * (phaseDiagonal (-(kapaevG a z)) * R) =
        Complex.exp (-(kapaevG a z)) • (exteriorLowerEntry * R) := by
      rw [←mul_assoc,exteriorLowerEntry_mul_phase,Matrix.smul_mul]
    unfold Y B
    rw [←sub_mul,←mul_sub,hDiff,negative_adjugate_bareSaddle_eq hz]
    change U * (I • (G * exteriorLowerEntry)) * (phaseDiagonal (-(kapaevG a z)) * R) = _
    simp only [Matrix.mul_smul,Matrix.smul_mul,mul_assoc,hPh,smul_smul,V]
  change Y = V • (U * (F * exteriorLowerEntry) * R) ∧ Y = V • (U * (G * exteriorLowerEntry) * R)
  exact ⟨by rwa [hSingle],hE⟩

/-- Exact upper exterior additive density, with the original frame on the
side that uses the upper-cone first recessive column after transport. -/
theorem actual_divided_upper_exterior_jump_second_column {a t : ℝ} (ht : 0 < t)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1) :
    let z := kapaevPhysicalUpperRay a t
    actualDividedUpperExteriorAdditiveJump a x t = (I * Complex.exp (-(kapaevG a z))) •
      (upperStokes (actualKapaevH 0 x - 4*(a : ℂ)^3) *
        (actualCyclicUpperFrame (-1) x z * exteriorLowerEntry) * branchGaugeInv (z + 2*(a : ℂ))) := by
  let z := kapaevPhysicalUpperRay a t
  have hz : z + 2*(a : ℂ) ≠ 0 := by
    intro he
    have hIm := congrArg Complex.im he
    have ht' : 0 < Real.sqrt 3 * t := mul_pos (Real.sqrt_pos.mpr (by norm_num)) ht
    simp [z,kapaevPhysicalUpperRay] at hIm
    linarith
  exact (actual_divided_branch_sub_of_lower_jump hz (actualCyclicPhysicalFrameJumps hx hZero z).2.2.2.1).2

/-- Exact lower exterior additive density, using the same outgoing column
of the original incident physical frame on the lower ray. -/
theorem actual_divided_lower_exterior_jump_second_column {a t : ℝ} (ht : 0 < t)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1) :
    let z := kapaevPhysicalLowerRay a t
    actualDividedLowerExteriorAdditiveJump a x t = (I * Complex.exp (-(kapaevG a z))) •
      (upperStokes (actualKapaevH 0 x - 4*(a : ℂ)^3) *
        (actualCyclicUpperFrame 2 x z * exteriorLowerEntry) * branchGaugeInv (z + 2*(a : ℂ))) := by
  let z := kapaevPhysicalLowerRay a t
  have hz : z + 2*(a : ℂ) ≠ 0 := by
    intro he
    have hIm := congrArg Complex.im he
    have ht' : 0 < Real.sqrt 3 * t := mul_pos (Real.sqrt_pos.mpr (by norm_num)) ht
    simp [z,kapaevPhysicalLowerRay] at hIm
    linarith
  exact (actual_divided_branch_sub_of_lower_jump hz (actualCyclicPhysicalFrameJumps hx hZero z).2.2.2.2.1).1

#print axioms actual_divided_upper_exterior_jump_second_column
#print axioms actual_divided_lower_exterior_jump_second_column

end WP.Analysis.PainleveKapaevSaddleActual
