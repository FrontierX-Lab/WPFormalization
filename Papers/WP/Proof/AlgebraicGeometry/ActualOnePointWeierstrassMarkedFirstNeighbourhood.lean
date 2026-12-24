import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartQuotient
import Mathlib.Algebra.DualNumber

/-! The first infinitesimal neighborhood of the actual Weierstrass mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MvPolynomial
open scoped DualNumber WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (R : Type*) [CommRing R] (A B : R)

private abbrev S := normalizedChartRing R A B 1
private abbrev x := normalizedChartVariable R A B 1 0
private abbrev z := normalizedChartVariable R A B 1 2

/-- The actual infinity ideal inside the original affine chart. -/
def markedChartIdeal : Ideal (S R A B) := RingHom.ker (normalizedMarkedEvaluation R A B)

/-- Coordinate algebra of the first infinitesimal neighborhood of the infinity mark. -/
abbrev MarkedChartFirstRing := S R A B ⧸ (markedChartIdeal R A B) ^ 2

private abbrev q := Ideal.Quotient.mk ((markedChartIdeal R A B) ^ 2)
private abbrev epsValues : Fin 3 → DualNumber R := ![DualNumber.eps, 1, 0]

private def markToDual : S R A B →ₐ[R] DualNumber R :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (epsValues R)) (by
    change normalizedChartIdeal R A B 1 ≤ RingHom.ker (MvPolynomial.aeval (epsValues R)).toRingHom
    rw [normalizedChartIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change MvPolynomial.aeval (epsValues R) (X 1 - 1) = 0
      simp [epsValues]
    · change MvPolynomial.aeval (epsValues R) (equation R A B) = 0
      simp only [equation, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        epsValues, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      simp [pow_succ, DualNumber.eps_mul_eps])

private theorem markToDual_variable (i : Fin 3) :
    markToDual R A B (normalizedChartVariable R A B 1 i) = epsValues R i :=
  MvPolynomial.aeval_X _ i

private theorem markToDual_fst : (TrivSqZeroExt.fstHom R R R).toRingHom.comp (markToDual R A B).toRingHom =
    normalizedMarkedEvaluation R A B := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    change (markToDual R A B (algebraMap R (S R A B) r)).fst =
      normalizedMarkedEvaluation R A B (algebraMap R (S R A B) r)
    rw [AlgHom.commutes, normalizedMarkedEvaluation_ground]
    rfl
  · intro i
    change (markToDual R A B (normalizedChartVariable R A B 1 i)).fst =
      normalizedMarkedEvaluation R A B (normalizedChartVariable R A B 1 i)
    rw [markToDual_variable, normalizedMarkedEvaluation_variable]
    fin_cases i <;> rfl

private theorem markedIdealSq_le_dualKernel :
    (markedChartIdeal R A B) ^ 2 ≤ RingHom.ker (markToDual R A B).toRingHom := by
  rw [pow_two, Ideal.mul_le]
  intro a ha b hb
  have hA : (markToDual R A B a).fst = 0 := (RingHom.congr_fun (markToDual_fst R A B) a).trans ha
  have hB : (markToDual R A B b).fst = 0 := (RingHom.congr_fun (markToDual_fst R A B) b).trans hb
  change markToDual R A B (a * b) = 0
  rw [map_mul]
  apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hA, hB]

private def firstToDual : MarkedChartFirstRing R A B →ₐ[R] DualNumber R :=
  Ideal.Quotient.liftₐ _ (markToDual R A B) (markedIdealSq_le_dualKernel R A B)

private theorem firstToDual_variable (i : Fin 3) :
    firstToDual R A B (q R A B (normalizedChartVariable R A B 1 i)) = epsValues R i :=
  markToDual_variable R A B i

private theorem first_x_sq : q R A B (x R A B) ^ 2 = 0 := by
  have h : x R A B ∈ markedChartIdeal R A B := by
    change normalizedMarkedEvaluation R A B (x R A B) = 0
    rw [normalizedMarkedEvaluation_variable]
    rfl
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow h 2)

private theorem first_z_sq : q R A B (z R A B) ^ 2 = 0 := by
  have h : z R A B ∈ markedChartIdeal R A B := by
    change normalizedMarkedEvaluation R A B (z R A B) = 0
    rw [normalizedMarkedEvaluation_variable]
    rfl
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow h 2)

private theorem first_z : q R A B (z R A B) = 0 := by
  have h := congrArg (q R A B) (normalizedChart_equation R A B 1)
  simp only [equation, map_sub, map_mul, map_pow, map_zero] at h
  change q R A B (normalizedChartVariable R A B 1 1) ^ 2 * q R A B (z R A B) -
    q R A B (x R A B) ^ 3 -
    algebraMap R (MarkedChartFirstRing R A B) A * q R A B (x R A B) * q R A B (z R A B) ^ 2 -
    algebraMap R (MarkedChartFirstRing R A B) B * q R A B (z R A B) ^ 3 = 0 at h
  have hy : q R A B (normalizedChartVariable R A B 1 1) = 1 := by
    rw [normalizedChartVariable_self, map_one]
  have hx3 : q R A B (x R A B) ^ 3 = 0 :=
    (pow_succ _ 2).trans (by rw [first_x_sq, zero_mul])
  have hz3 : q R A B (z R A B) ^ 3 = 0 :=
    (pow_succ _ 2).trans (by rw [first_z_sq, zero_mul])
  simpa only [hy, one_pow, one_mul, hx3, first_z_sq, hz3, mul_zero, sub_zero] using h

private def dualToFirst : DualNumber R →ₐ[R] MarkedChartFirstRing R A B :=
  DualNumber.lift ⟨(Algebra.ofId R (MarkedChartFirstRing R A B), q R A B (x R A B)),
    by simpa only [pow_two] using first_x_sq R A B, fun _ => Commute.all _ _⟩

private theorem dualToFirst_eps : dualToFirst R A B DualNumber.eps = q R A B (x R A B) :=
  DualNumber.lift_apply_eps _

/-- The original mark has first neighborhood the dual numbers, with epsilon
equal to the class of the actual parameter `X/Y`. -/
def markedChartFirstEquiv : MarkedChartFirstRing R A B ≃ₐ[R] DualNumber R := by
  refine AlgEquiv.ofAlgHom (firstToDual R A B) (dualToFirst R A B) ?_ ?_
  · apply DualNumber.algHom_ext
    change firstToDual R A B (dualToFirst R A B DualNumber.eps) = DualNumber.eps
    rw [dualToFirst_eps, firstToDual_variable]
    rfl
  · apply AlgHom.coe_ringHom_injective
    apply Ideal.Quotient.ringHom_ext
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change dualToFirst R A B (firstToDual R A B (algebraMap R (MarkedChartFirstRing R A B) r)) =
        algebraMap R (MarkedChartFirstRing R A B) r
      rw [AlgHom.commutes, AlgHom.commutes]
    · intro i
      change dualToFirst R A B (firstToDual R A B (q R A B (normalizedChartVariable R A B 1 i))) =
        q R A B (normalizedChartVariable R A B 1 i)
      rw [firstToDual_variable]
      fin_cases i
      · exact dualToFirst_eps R A B
      · change dualToFirst R A B 1 = q R A B (normalizedChartVariable R A B 1 1)
        rw [normalizedChartVariable_self, map_one, map_one]
      · change dualToFirst R A B 0 = q R A B (z R A B)
        rw [map_zero, first_z]

theorem markedChartFirstEquiv_parameter :
    markedChartFirstEquiv R A B (q R A B (x R A B)) = DualNumber.eps := firstToDual_variable R A B 0

theorem markedChartFirstEquiv_fst_quotient (a : S R A B) :
    (markedChartFirstEquiv R A B (Ideal.Quotient.mk ((markedChartIdeal R A B) ^ 2) a)).fst =
      normalizedMarkedEvaluation R A B a :=
  RingHom.congr_fun (markToDual_fst R A B) a

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
