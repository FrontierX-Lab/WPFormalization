import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.TensorProduct.Maps

/-! A finite collection of smooth affine algebras over the actual base
has smooth models over one common finite coefficient subalgebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Every finite set of coefficients defines a particular subalgebra of the
actual base ring. -/
abbrev affineFiniteCoefficientAlgebra (K R : Type) [Field K] [CommRing R] [Algebra K R]
    (s : Finset R) : Subalgebra K R :=
  Algebra.adjoin K (s : Set R)

variable {K R A : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra R A]

/-- A smooth affine algebra with its original scalar descent isomorphism. -/
structure SmoothAffineCoefficientModel (B : Subalgebra K R) (A : Type)
    [CommRing A] [Algebra R A] where
  ring : Type
  [commRing : CommRing ring]
  [algebra : Algebra B ring]
  smooth : Algebra.Smooth B ring
  geometry : R ⊗[B] ring ≃ₐ[R] A

private def SmoothAffineCoefficientModel.changeCoefficients {B C : Subalgebra K R}
    (h : B ≤ C) (m : SmoothAffineCoefficientModel B A) : SmoothAffineCoefficientModel C A := by
  let : CommRing m.ring := m.commRing
  let : Algebra B m.ring := m.algebra
  let : Algebra.Smooth B m.ring := m.smooth
  let : Algebra B C := (Subalgebra.inclusion h).toRingHom.toAlgebra
  let : IsScalarTower B C R := IsScalarTower.of_algebraMap_eq' rfl
  exact {
    ring := C ⊗[B] m.ring
    smooth := Algebra.Smooth.baseChange _ _ _
    geometry := (Algebra.TensorProduct.cancelBaseChange B C R R m.ring).trans m.geometry }

/-- A smooth affine algebra over the original base has a smooth model
at one of the literal finite coefficient stages. -/
theorem exists_smoothAffineCoefficientModel [Algebra.Smooth R A] :
    ∃ s : Finset R,
      Nonempty (SmoothAffineCoefficientModel (affineFiniteCoefficientAlgebra K R s) A) := by
  obtain ⟨B, C, _, _, hB, hSmooth, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg K R A
  obtain ⟨s, rfl⟩ := hB
  exact ⟨s, ⟨{ ring := C, smooth := hSmooth, geometry := e.symm }⟩⟩

/-- A finite collection of actual smooth affine algebras admits smooth
models on a single common Noetherian coefficient stage. -/
theorem exists_common_smoothAffineCoefficientModel {ι : Type} [Finite ι]
    (A : ι → Type) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Algebra.Smooth R (A i)] :
    ∃ s : Finset R, ∀ i,
      Nonempty (SmoothAffineCoefficientModel (affineFiniteCoefficientAlgebra K R s) (A i)) := by
  classical
  let := Fintype.ofFinite ι
  choose s hModel using fun i => exists_smoothAffineCoefficientModel (K := K) (R := R) (A := A i)
  let t := Finset.univ.biUnion s
  refine ⟨t, fun i => ?_⟩
  obtain ⟨m⟩ := hModel i
  have h : affineFiniteCoefficientAlgebra K R (s i) ≤ affineFiniteCoefficientAlgebra K R t :=
    Algebra.adjoin_mono fun x hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  exact ⟨m.changeCoefficients h⟩

end WP.AlgebraicGeometry.MarkedCurves
