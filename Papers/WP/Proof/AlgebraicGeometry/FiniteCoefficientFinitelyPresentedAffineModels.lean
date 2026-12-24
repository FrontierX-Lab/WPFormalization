import Papers.WP.Proof.AlgebraicGeometry.FiniteCoefficientSmoothAffineModels
import Mathlib.RingTheory.Extension.Presentation.Core

/-! Finite presentations of genuine affine algebras determine finite
coefficient models, retaining the literal scalar extension algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K R A : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra R A]

/-- A finitely presented affine algebra with its actual scalar comparison. -/
structure FinitelyPresentedAffineCoefficientModel (B : Subalgebra K R) (A : Type)
    [CommRing A] [Algebra R A] where
  ring : Type
  [commRing : CommRing ring]
  [algebra : Algebra B ring]
  finitePresentation : Algebra.FinitePresentation B ring
  geometry : R ⊗[B] ring ≃ₐ[R] A

private def FinitelyPresentedAffineCoefficientModel.changeCoefficients {B C : Subalgebra K R}
    (h : B ≤ C) (M : FinitelyPresentedAffineCoefficientModel B A) :
    FinitelyPresentedAffineCoefficientModel C A := by
  let : CommRing M.ring := M.commRing
  let : Algebra B M.ring := M.algebra
  let : Algebra.FinitePresentation B M.ring := M.finitePresentation
  let : Algebra B C := (Subalgebra.inclusion h).toRingHom.toAlgebra
  let : IsScalarTower B C R := IsScalarTower.of_algebraMap_eq' rfl
  exact { ring := C ⊗[B] M.ring
          finitePresentation := inferInstance
          geometry := (Algebra.TensorProduct.cancelBaseChange B C R R M.ring).trans M.geometry }

/-- Choose a single finite presentation and retain the genuine coefficients
of each of its finitely many polynomial relations. -/
theorem exists_finitelyPresentedAffineCoefficientModel [Algebra.FinitePresentation R A] :
    ∃ s : Finset R,
      Nonempty
        (FinitelyPresentedAffineCoefficientModel (affineFiniteCoefficientAlgebra K R s) A) := by
  let P := Algebra.Presentation.ofFinitePresentation R A
  let s := P.finite_coeffs.toFinset
  let B := affineFiniteCoefficientAlgebra K R s
  have _ : P.HasCoeffs B := by
    constructor
    intro r hr
    have h : r ∈ s := P.finite_coeffs.mem_toFinset.mpr hr
    exact ⟨⟨r, Algebra.subset_adjoin h⟩, rfl⟩
  exact ⟨s, ⟨{
    ring := P.ModelOfHasCoeffs B
    finitePresentation := inferInstance
    geometry := P.tensorModelOfHasCoeffsEquiv B }⟩⟩

/-- A finite family of finitely presented affine algebras has actual
finitely presented models over the same finite coefficient stage. -/
theorem exists_common_finitelyPresentedAffineCoefficientModel {ι : Type} [Finite ι]
    (A : ι → Type) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Algebra.FinitePresentation R (A i)] :
    ∃ s : Finset R, ∀ i, Nonempty
      (FinitelyPresentedAffineCoefficientModel (affineFiniteCoefficientAlgebra K R s) (A i)) := by
  classical
  let := Fintype.ofFinite ι
  choose s hModel using fun i ↦ exists_finitelyPresentedAffineCoefficientModel
    (K := K) (R := R) (A := A i)
  let t := Finset.univ.biUnion s
  refine ⟨t, fun i ↦ ?_⟩
  obtain ⟨M⟩ := hModel i
  have h : affineFiniteCoefficientAlgebra K R (s i) ≤ affineFiniteCoefficientAlgebra K R t :=
    Algebra.adjoin_mono fun r hr ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hr⟩
  exact ⟨M.changeCoefficients h⟩

end WP.AlgebraicGeometry.MarkedCurves
