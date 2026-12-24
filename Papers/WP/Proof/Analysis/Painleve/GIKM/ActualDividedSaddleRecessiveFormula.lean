import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedSaddleAdditiveResidual

/-! The additive jump on the whole physical saddle uses only the exact
recessive first column of the original entire Lax frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix PainleveKapaevActual PainleveInfinityActual PainleveVerticalActual
open scoped Matrix.Norms.Elementwise

def saddleUpperEntry : Mat2 := !![0,1;0,0]

private theorem upperStokes_one_sub (s : ℂ) : 1 - upperStokes (-s) = s • saddleUpperEntry := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [upperStokes,saddleUpperEntry,Matrix.one_apply]

private theorem upperStokes_mul_neg (s : ℂ) : upperStokes s * upperStokes (-s) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [upperStokes,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

private theorem saddleUpperEntry_mul_phase (g : ℂ) :
    saddleUpperEntry * phaseDiagonal (-g) = Complex.exp g • saddleUpperEntry := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [saddleUpperEntry,phaseDiagonal,Matrix.mul_apply,Fin.sum_univ_two]

theorem negative_adjugate_bareSaddle_eq {a : ℝ} {z : ℂ} (hz : z + 2 * (a : ℂ) ≠ 0) :
    -Matrix.adjugate (kapaevFiveComponentBareFrame a z) =
      phaseDiagonal (-(kapaevG a z)) * branchGaugeInv (z + 2 * (a : ℂ)) := by
  let P := kapaevFiveComponentBareFrame a z
  let Q := phaseDiagonal (-(kapaevG a z)) * branchGaugeInv (z + 2 * (a : ℂ))
  have hD : P.det = -1 := kapaevFiveComponentBareFrame_det hz
  have hAdj : P * (-P.adjugate) = 1 := by rw [mul_neg,mul_adjugate,hD,neg_one_smul,neg_neg]
  have hInv : Q * P = 1 := by
    unfold P Q kapaevFiveComponentBareFrame
    simp only [mul_assoc,←mul_assoc (branchGaugeInv _), (branchGauge_inverse hz).1, one_mul,
      (phaseDiagonal_inverse (kapaevG a z)).2]
  calc
    -P.adjugate = Q * P * (-P.adjugate) := by rw [hInv,one_mul]
    _ = Q := by rw [mul_assoc,hAdj,mul_one]

/-- The exact additive jump has the decaying phase with no contribution
from the growing column. This is a matrix identity on the entire physical curve. -/
theorem actual_divided_saddle_additive_jump_recessive {a : ℝ} (ha : 0 < a)
    {x : ℂ} (hx : x ∈ actualKapaevRegularSet 0) (hZero : actualCyclicStokesJump 0 x = 1)
    (q : ℝ) (i j : Fin 2) :
    let z := saddleContour a q
    let s := if q < 0 then actualPhysicalSaddleMultiplier x - I else actualPhysicalSaddleMultiplier x
    actualDividedSaddleAdditiveJump a x i j q =
      ((s * Complex.exp (kapaevG a z)) •
        (upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3) *
          (actualCyclicUpperFrame 0 x z * saddleUpperEntry) *
          branchGaugeInv (z + 2 * (a : ℂ)))) i j := by
  dsimp only
  let z := saddleContour a q
  let s := if q < 0 then actualPhysicalSaddleMultiplier x - I else actualPhysicalSaddleMultiplier x
  let U := upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3)
  let F := actualCyclicUpperFrame 0 x z
  let G := actualCyclicUpperFrame (if q < 0 then -1 else 2) x z
  have hFG : F = G * upperStokes s := by
    obtain ⟨h₁,h₂,_⟩ := actualCyclicPhysicalFrameJumps hx hZero z
    by_cases hq : q < 0
    · simpa only [F,G,s,ite_eq_left hq] using h₁
    · simpa only [F,G,s,ite_eq_right hq] using h₂
  have hGF : G = F * upperStokes (-s) := by rw [hFG,mul_assoc,upperStokes_mul_neg,mul_one]
  have hDiff : F - G = s • (F * saddleUpperEntry) := by
    calc
      F - G = F * (1 - upperStokes (-s)) := by rw [hGF,mul_sub,mul_one]
      _ = _ := by rw [upperStokes_one_sub,Matrix.mul_smul]
  have hz : z + 2 * (a : ℂ) ≠ 0 := slitPlane_ne_zero (saddleContour_shift_slit ha q)
  let B := -Matrix.adjugate (kapaevFiveComponentBareFrame a z)
  change (U * F * B) i j - (U * G * B) i j = _
  rw [←Matrix.sub_apply,←sub_mul,←mul_sub,hDiff]
  change (U * (s • (F * saddleUpperEntry)) * B) i j = _
  dsimp only [B]
  rw [negative_adjugate_bareSaddle_eq hz]
  have hm : saddleUpperEntry * (phaseDiagonal (-(kapaevG a z)) *
      branchGaugeInv (z + 2 * (a : ℂ))) =
      Complex.exp (kapaevG a z) • (saddleUpperEntry * branchGaugeInv (z + 2 * (a : ℂ))) := by
    rw [←mul_assoc,saddleUpperEntry_mul_phase,Matrix.smul_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,mul_assoc,hm,smul_smul,s,U,F,z]

#print axioms actual_divided_saddle_additive_jump_recessive

end WP.Analysis.PainleveKapaevSaddleActual
