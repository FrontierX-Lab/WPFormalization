import Papers.WP.Proof.Analysis.Cohomology.ActualFourMarkedPsiPairing
import Papers.WP.Proof.Intersection.GenusZero

/-! The marked cotangent classes on the original compactified four-point
base recover the top pure ψ pairing for that fixed type. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.MarkedFubiniStudy

open ProjectiveRealCohomology ProjectiveCohomologyComputation

/-- The original total de Rham multiplication is commutative, as verified
by its actual dual-number comparison. The ring operations are reused. -/
@[instance_reducible]
def actualFourMarkedCohomologyCommRing : CommRing RealProjectiveCohomology where
  __ := (inferInstance : Ring RealProjectiveCohomology)
  mul_comm x y := by
    apply realProjectiveDualNumberEquiv.injective
    simpa only [map_mul] using
      mul_comm (realProjectiveDualNumberEquiv x) (realProjectiveDualNumberEquiv y)

attribute [local instance] actualFourMarkedCohomologyCommRing

/-- The original pure intersection identity in type (0,4), on the
actual marked curvature classes and their actual cup product. -/
theorem actualFourMarkedPsi_pure_identification (P : WP.PsiTheory) (d : Fin 4 → ℕ)
    (hDegree : (∑ i, d i) = WP.dimension 0 4) :
    realTotalPairing (∏ i, (actualFourMarkedPsiClass i) ^ (d i)) =
      WP.pure P 0 (List.ofFn d) := by
  have hOne : (∑ i, d i) = 1 := by
    simpa [WP.dimension] using hDegree
  have hFactorial (i : Fin 4) : (d i).factorial = 1 := by
    have hi : d i ≤ 1 := by
      rw [← hOne]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with hz | ho
    · simp [hz]
    · simp [ho]
  have hProduct : ((List.ofFn d).map (fun k => (k.factorial : ℝ))).prod = 1 := by
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply, hFactorial, Nat.cast_one,
      Finset.prod_const_one]
  have hPure : WP.pure P 0 (List.ofFn d) = 1 := by
    have hSum : (List.ofFn d).sum = (List.ofFn d).length - 3 := by
      rw [List.sum_ofFn, List.length_ofFn]
      exact hOne
    rw [WP.pure_genus_zero P (List.ofFn d) (by simp) hSum, hProduct]
    norm_num
  have hClass (i : Fin 4) :
      actualFourMarkedPsiClass i = realProjectiveDGA.evenToTotal realCurvatureClass := by
    unfold actualFourMarkedPsiClass realCurvatureClass
    rw [actualFourMarkedPsiCycle_eq]
  let c := realProjectiveDGA.evenToTotal realCurvatureClass
  have hPowers : (∏ i : Fin 4, c ^ d i) = c := by
    calc
      _ = c ^ (∑ i : Fin 4, d i) := Finset.prod_pow_eq_pow_sum Finset.univ d c
      _ = c := by rw [hOne, pow_one]
  simp_rw [hClass]
  exact (congrArg realTotalPairing hPowers).trans (realTotalPairing_curvature.trans hPure.symm)

end WP.Geometry.MarkedFubiniStudy
