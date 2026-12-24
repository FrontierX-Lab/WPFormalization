import Papers.WP.Proof.Analysis.Cohomology.ActualFourMarkedIntrinsicLogarithmicClass
import Papers.WP.Proof.Analysis.Cohomology.ActualFourMarkedPureIdentification
import Papers.WP.Proof.External.Classical.ActualFourMarkedPositiveChannels
import Papers.WP.Proof.External.Classical.ActualProjectiveWPClassByArea
import Papers.WP.Proof.External.Classical.ActualTrinionForgetfulMaps

/-! A supplied form on the original four-marked parameter line determines
its class from one cusp comparison. The unshifted and shifted pairings
then use the same genuine cotangent classes and proper logarithmic cut. -/

noncomputable section
set_option autoImplicit false

namespace WP.External.TopPairing

open WP.AlgebraicGeometry WP.Geometry.MarkedFubiniStudy WP.V5.GenuineChildCut
open WP.Geometry.ProjectiveRealCohomology WP.Geometry.ProjectiveCohomologyComputation
open WP.Geometry.ProjectiveStokes WP.Geometry.ProjectiveDeRham WP.Geometry.ProjectiveWedge
open MeasureTheory
open scoped ENNReal

attribute [local instance] actualFourMarkedCohomologyCommRing

/-- The proper logarithmic cut has square zero in the actual total de Rham ring. -/
theorem fourMarked_logarithmic_square :
    actualFourMarkedIntrinsicLogarithmicClass ^ 2 = 0 := by
  rw [actualFourMarkedIntrinsicLogarithmicClass_eq_psi 0, actualFourMarkedPsiClass,
    actualFourMarkedPsiCycle_eq]
  change (realProjectiveDGA.evenToTotal realCurvatureClass) ^ 2 = 0
  apply realProjectiveDualNumberEquiv.injective
  rw [map_pow, realProjectiveDualNumberEquiv_curvature, DualNumber.eps_pow_two, map_zero]

/-- The full, extended positive length integral summed over the three channels
agrees with the proper logarithmic product and cotangent shifts. -/
theorem fourMarked_channels_eq_pairing (L : Fin 4 → ℝ) (hL : 0 ≤ L 0) :
    (∑ i : Fin 3, fourMarkedChannelMass (L 0) (L i.succ)) =
      ENNReal.ofReal (realTotalPairing
        ((2 * Real.pi ^ 2) • actualFourMarkedIntrinsicLogarithmicClass +
          ∑ i, (L i ^ 2 / 2) • actualFourMarkedPsiClass i)) := by
  rw [fourMarkedChannelMass_sum L hL, actualFourMarkedIntrinsicLogarithmicClass_shifted]

variable (a : realProjectiveDGA.cycles) (h₀ : a.val.val.1 = 0)
    (hc : (∫ z : ℂ, (formDensity a.val.val.2.2 false z).re) =
      (∑ _i : Fin 3, fourMarkedChannelMass 0 0).toReal)

include h₀ in
/-- A chart comparison at the all-cusp surface is equivalent to equality
of the class of the given form with the geometric logarithmic class. -/
theorem fourMarked_wolpert_iff_cusp_area :
    realProjectiveDGA.classMap a =
      (2 * Real.pi ^ 2) • actualFourMarkedIntrinsicLogarithmicClass ↔
    (∫ z : ℂ, (formDensity a.val.val.2.2 false z).re) =
      (∑ _i : Fin 3, fourMarkedChannelMass 0 0).toReal := by
  have hs : ((2 * Real.pi ^ 2) • actualFourMarkedIntrinsicLogarithmicClass) ^ 2 = 0 := by
    rw [smul_pow, fourMarked_logarithmic_square, smul_zero]
  have h := fourMarkedChannelMass_sum (fun _ => 0) le_rfl
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, Finset.sum_const_zero, add_zero] at h
  rw [projectiveClass_eq_iff_density a h₀ _ hs, map_smul, smul_eq_mul,
    actualFourMarkedIntrinsicLogarithmicClass_pairing, mul_one, h,
    ENNReal.toReal_ofReal (by positivity)]

/-- Store the class of the given form. The logarithmic class is the proper
pushforward of the original two sections and the psi classes use their connections. -/
def fourMarkedClassesOfCuspArea : DMClasses.{0} 0 4 where
  Carrier := RealProjectiveCohomology
  psi := actualFourMarkedPsiClass
  kappa₁ := actualFourMarkedIntrinsicLogarithmicClass
  wpClass := realProjectiveDGA.classMap a
  integral := realTotalPairing
  wolpert := (fourMarked_wolpert_iff_cusp_area a h₀).mpr hc
  dimension_vanish m d h := by
    have ht : m + ∑ i, d i ≠ 1 := h
    simp only [← actualFourMarkedIntrinsicLogarithmicClass_eq_psi,
      Finset.prod_pow_eq_pow_sum, ← pow_add]
    by_cases hz : m + ∑ i, d i = 0
    · rw [hz, pow_zero, ← realProjectiveDualNumberEquiv_integral,
        realProjectiveDualNumberEquiv_one]
      rfl
    · rw [pow_eq_zero_of_le (by omega : 2 ≤ m + ∑ i, d i)
        fourMarked_logarithmic_square, map_zero]

/-- The first stable forgetful step, with both maps and all section relations. -/
theorem fourMarked_forgetful_maps :
    ForgetfulAt actualTrinionPointClasses (fourMarkedClassesOfCuspArea a h₀ hc) :=
  trinion_forgetfulAt _ actualFourMarkedIntrinsicLogarithmicClass_eq_psi
    actualFourMarkedIntrinsicLogarithmicClass_pairing fourMarked_logarithmic_square

end WP.External.TopPairing
