import Papers.WP.Proof.External.Classical.ActualProjectiveWPClassByArea

/-! In type (1,1) the only area comparison needed is at the cusp.
The output comparison holds at every physical length. -/

noncomputable section
set_option autoImplicit false
namespace WP.External.TopPairing

open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
open WP.Geometry.ProjectiveRealCohomology WP.Geometry.ProjectiveCohomologyComputation
open WP.Geometry.ProjectiveStokes WP.Geometry.ProjectiveDeRham WP.Geometry.ProjectiveWedge
open WP.V5.GenuineChildCut.OneBoundary MeasureTheory
open scoped ENNReal

attribute [local instance] complexStableOnePointCohomologyCommRing

variable {A : Type*} [CommRing A] (pull : RealProjectiveCohomology →+* A)
    (S : A) (push : A →+ RealProjectiveCohomology)
    (hS : S ^ 2 = -(pull markedShortCotangentClass * S))
    (hp : ∀ a, push (pull a * S) = a)
    (a : realProjectiveDGA.cycles) (h₀ : a.val.val.1 = 0)
    (hc : (∫ z : ℂ, (formDensity a.val.val.2.2 false z).re) / 2 =
      (∫⁻ x in {x : Fin 1 → ℝ | ∀ j, 0 < x j},
        ENNReal.ofReal (originalOneHoledHalfGap 0 (x 0)) *
          ∏ j : Fin 1, ENNReal.ofReal (x j)).toReal)

include hS hp h₀ hc in
/-- Recover the class of the supplied form as the multiple of the actual
logarithmic square on the given section data. -/
theorem oneHoled_wolpert_of_cusp_area :
    realProjectiveDGA.classMap a = (2 * Real.pi ^ 2) •
      genusOneLogarithmicClass markedShortCotangentClass pull S push := by
  rw [genusOneLogarithmicClass_eq_cotangent markedShortCotangentClass pull S push
    actualMarkedCotangent_sq_zero hS hp]
  exact (oneHoled_class_iff_cusp_integral a h₀).mpr hc

/-- The class of the form itself is stored, including its zero-degree normalization. -/
def oneHoledClassesOfCuspArea : DMClasses.{0} 1 1 :=
  actualMarkedLogarithmicClasses pull S push hS hp (realProjectiveDGA.classMap a)
    (oneHoled_wolpert_of_cusp_area pull S push hS hp a h₀ hc)

/-- The three prescribed roles and the weighted pairing are unchanged. -/
theorem oneHoledClassesOfCuspArea_fields :
    let D := oneHoledClassesOfCuspArea pull S push hS hp a h₀ hc
    D.wpClass = realProjectiveDGA.classMap a ∧
      D.kappa₁ = genusOneLogarithmicClass markedShortCotangentClass pull S push ∧
      D.psi 0 = markedShortCotangentClass ∧ D.integral = complexStableOnePointOrbifoldPairing :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The original positive length integral uses the same class at every length.
This statement still requires the separate orbit formula for total WP mass. -/
theorem oneHoled_length_integral_of_cusp_area (L : Fin 1 → ℝ) (hL : 0 ≤ L 0) :
    let D := oneHoledClassesOfCuspArea pull S push hS hp a h₀ hc
    (∫⁻ x in {x : Fin 1 → ℝ | ∀ j, 0 < x j},
      ENNReal.ofReal (originalOneHoledHalfGap (L 0) (x 0)) *
        ∏ j : Fin 1, ENNReal.ofReal (x j)).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension 1 1) /
        (dimension 1 1).factorial :=
  actualOneHoled_coordinate_eq_marked_pairing pull S push hS hp _
    (oneHoled_wolpert_of_cusp_area pull S push hS hp a h₀ hc) L hL

end WP.External.TopPairing
