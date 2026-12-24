import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralTransportReduction
import Papers.WP.Proof.AlgebraicGeometry.ActualLocalProjectivePresentations

/-! Finite diagonal from vanishing of primitive reductions in the original frame algebra. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {g n : ℕ}

/-- The geometric vanishing test uses only sections on the original two families. -/
def stableGeometricReduction (g n : ℕ) : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] (V : ValuationSubring K) [Algebra ℂ V]
    (F G : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n)
    (a : cartesianStableFamily F (Spec.algebraMap V K) ≅
      cartesianStableFamily G (Spec.algebraMap V K)),
    ∃ m, ∀ d, m ≤ d → stablePowerReduction F G a d

theorem stableValuativeExtension_of_geometricReduction (hr : 2 < 2 * g + n)
    (h : stableGeometricReduction g n) : stableValuativeExtension g n := by
  intro K _ _ V s F G
  let _ : Algebra ℂ V := (Spec.preimage s).hom.toAlgebra
  obtain ⟨k,hk⟩ := actualLocalProjectivePresentations F hr
  obtain ⟨l,hl⟩ := actualLocalProjectivePresentations G hr
  intro b
  let e : cartesianStableFamily F (Spec.algebraMap V K) ≅
      cartesianStableFamily G (Spec.algebraMap V K) := asIso
    (show cartesianStableFamily F (Spec.algebraMap V K) ⟶
      cartesianStableFamily G (Spec.algebraMap V K) from b)
  exact exists_markedExtension_of_stableTransportIntegral F G hr hk hl e
    (stableTransportIntegral_of_reduction F G e (h V F G e))
    (stableTransportIntegral_of_reduction G F e.symm (h V G F e.symm))

theorem exists_actualStableFiniteDiagonal_of_geometricReduction {S : Scheme.{0}}
    (F G : StableMarkedCurveFamily S g n) (s : S ⟶ Spec (CommRingCat.of ℂ))
    (hr : 2 < 2 * g + n) (h : stableGeometricReduction g n) :
    ∃ Q : Over S, Nonempty ((actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Q) ∧
      IsProper Q.hom ∧ IsFinite Q.hom ∧ FormallyUnramified Q.hom ∧
      LocallyOfFinitePresentation Q.hom :=
  exists_actualStableFiniteDiagonal_of_valuativeExtension F G s hr
    (stableValuativeExtension_of_geometricReduction hr h)

end WP.AlgebraicGeometry.MarkedCurves
