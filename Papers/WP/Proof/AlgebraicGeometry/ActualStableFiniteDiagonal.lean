import Papers.WP.Proof.AlgebraicGeometry.ActualStableGeometricVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableGeometricReduction

/-! Finiteness of the marked diagonal throughout the stable range over the complex numbers. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ}

theorem stableGeometricReduction_all (g n : ℕ) : stableGeometricReduction g n := by
  intro K _ _ V _ F G a
  exact ⟨0, fun d _ => ValuedPower.reduction F G a d⟩

theorem stableValuativeExtension_all (hr : 2 < 2 * g + n) : stableValuativeExtension g n :=
  stableValuativeExtension_of_geometricReduction hr (stableGeometricReduction_all g n)

/-- Over any complex base the isomorphism sheaf of two stable families has a finite,
proper, formally unramified and locally finitely presented representative. -/
theorem exists_actualStableFiniteDiagonal {S : Scheme.{0}}
    (F G : StableMarkedCurveFamily S g n) (s : S ⟶ Spec (CommRingCat.of ℂ))
    (hr : 2 < 2 * g + n) :
    ∃ Q : Over S, Nonempty ((actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Q) ∧
      IsProper Q.hom ∧ IsFinite Q.hom ∧ FormallyUnramified Q.hom ∧
      LocallyOfFinitePresentation Q.hom :=
  exists_actualStableFiniteDiagonal_of_valuativeExtension F G s hr
    (stableValuativeExtension_all hr)

end WP.AlgebraicGeometry.MarkedCurves
