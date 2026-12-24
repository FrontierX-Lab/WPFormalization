import Papers.WP.Proof.Local.GenuineCutModuli.ActualWeilPeterssonModuliFamily
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ActualPantsPeripheralIsotropy
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionTopPairing

/-! The normalized WP measure and the algebraic fundamental point degree
agree in the three-marked genus-zero base case. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open WP WP.External WP.AlgebraicGeometry
open WP.V5.Local.BorderedWP.TraceCoordinates

namespace WP.V5.GenuineChildCut

/-- The actual stable total family has unnormalized WP mass one on the
three-labelled-pants slice for every nonnegative boundary tuple. -/
theorem actualWPModuliMeasure_trinion_univ (L : Fin 3 → ℝ) (hL : ∀ i, 0 ≤ L i) :
    actualWPModuliMeasure 0 3 L univ = 1 := by
  have st : Stable 0 3 := by decide
  obtain ⟨O⟩ := actualWPStableMeasure_orbifold 0 3 st L hL
  have hMass := actual_pants_orbifold_mass_one_of_labelled_peripherals _ O
  have hMap := map_actualWPStableModuliEquiv 0 3 L st hL
  calc
    actualWPModuliMeasure 0 3 L univ =
        ((actualWPModuliMeasure 0 3 L).map (actualWPStableModuliEquiv 0 3 L st hL)) univ := by
      rw [Measure.map_apply (actualWPStableModuliEquiv 0 3 L st hL).measurable
        MeasurableSet.univ, preimage_univ]
    _ = 1 := by rw [hMap, hMass]

/-- The actual physical WP mass of the labelled pair of pants agrees
with the degree of the fundamental cycle of the complex base point. -/
theorem actualTrinionWPVolume_eq_point_degree (L : Fin 3 → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure 0 3 L univ).toReal =
      (actualFieldPointCycleDegree ℂ (actualFieldPointFundamentalCycle ℂ) : ℝ) := by
  rw [actualWPModuliMeasure_trinion_univ L hL, actualFieldPointFundamentalCycle_degree]
  simp

/-- The actual pair-of-pants mass is the shifted top pairing on the complex point
representing the trinion. -/
theorem actualTrinionWPVolume_eq_pointClass (L : Fin 3 → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure 0 3 L univ).toReal =
      actualTrinionPointClasses.integral
        ((actualTrinionPointClasses.wpClass +
          ∑ i, (L i ^ 2 / 2) • actualTrinionPointClasses.psi i) ^ dimension 0 3) /
      (dimension 0 3).factorial := by
  have hMass := actualWPModuliMeasure_trinion_univ L hL
  norm_num [dimension, hMass, actualTrinionPointClasses_integral_one]

/-- On the actual three-labelled-pants slice, the geometric shifted
top pairing in any realization equals the actual WP volume. -/
theorem actualTrinionWPVolume_eq_shifted_class {P : PsiTheory}
    (I : IntersectionRealization.{0} P) (L : Fin 3 → ℝ) (hL : ∀ i, 0 ≤ L i) :
    let D := I.classes 0 3
    (actualWPModuliMeasure 0 3 L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension 0 3) /
          (dimension 0 3).factorial := by
  have hInt := I.pure_identification 0 3 (fun _ => 0) (by decide) (by norm_num [dimension])
  have hOne : (I.classes 0 3).integral 1 = 1 := by
    simpa [pure, P.base₀, List.ofFn_const] using hInt
  norm_num [dimension, actualWPModuliMeasure_trinion_univ L hL, hOne]

end WP.V5.GenuineChildCut
