import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCohomologyFields

/-! The fundamental integral, the marked cotangent classes and the logarithmic class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External
variable {g n : ℕ}


def stableData (h : WP.Stable g n) : DMClasses.{0} g n :=
  classesFromCusp h (smoothCusp h) (smoothCuspLaw h)

theorem stableData_integral (h : WP.Stable g n) :
    (stableData h).integral = actualIntegral h := rfl

theorem stableData_marked (h : WP.Stable g n) :
    (stableData h).psi = marked h := rfl

theorem stableData_logarithmic (h : WP.Stable g n) :
    (stableData h).kappa₁ = kappa₁ h := rfl

theorem stableData_fields (h : WP.Stable g n) :
    EvenCohomologyFields.ofDM (stableData h) = stableAlgebra h := by
  change EvenCohomologyFields.ofDM
    (classesFromCusp h (smoothCusp h) (smoothCuspLaw h)) = _
  rw [← cohomologyData_stable h, cohomologyData_fields, classAlgebra_stable h]

theorem cohomologyData_mixed (h : WP.Stable g n) (m : ℕ) (d : Fin n → ℕ) :
    mixedIntegral (cohomologyData g n) m d =
      actualIntegral h (@mixedProduct n (Carrier h) (ring h) (kappa₁ h) (marked h) m d) := by
  rw [cohomologyData_stable h]
  change (stableData h).integral (@mixedProduct n (stableData h).Carrier (stableData h).ring
    (stableData h).kappa₁ (stableData h).psi m d) = _
  rw [stableData_integral, stableData_logarithmic, stableData_marked]
  rfl

theorem cohomologyData_pure (h : WP.Stable g n) (d : Fin n → ℕ) :
    mixedIntegral (cohomologyData g n) 0 d =
      actualIntegral h (@markedProduct n (Carrier h) (ring h) (marked h) d) := by
  rw [cohomologyData_mixed h, mixedProduct_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
