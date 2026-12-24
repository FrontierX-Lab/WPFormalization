import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeCriticalDerivatives
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! The actual diagonal section of the ambient family after the critical base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra KaehlerDifferential Module TensorProduct

namespace WP.AlgebraicGeometry

section Diagonal

variable {R A C : Type*} [CommRing R] [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]

/-- The strict diagonal section map of the actual ambient family over a new scalar base. -/
def relativeNodeAmbientDiagonal (a : A →ₐ[R] C) : C ⊗[R] A →ₐ[C] C :=
  { __ := (Algebra.TensorProduct.lift (AlgHom.id R C) a (fun _ _ => .all _ _)).toRingHom
    commutes' := fun x => by
      change (Algebra.TensorProduct.lift (AlgHom.id R C) a (fun _ _ => .all _ _)) (x ⊗ₜ[R] 1) = _
      simp }

set_option maxHeartbeats 500000 in
@[simp]
theorem relativeNodeAmbientDiagonal_tmul (a : A →ₐ[R] C) (c : C) (x : A) :
    relativeNodeAmbientDiagonal a (c ⊗ₜ[R] x) = c * a x := by
  change (Algebra.TensorProduct.lift (AlgHom.id R C) a (fun _ _ => .all _ _)) (c ⊗ₜ[R] x) = _
  rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply]

/-- A translated actual coordinate vanishes along the strict diagonal section. -/
def relativeNodeAmbientTranslatedCoordinate (a : A →ₐ[R] C) (x : A) : C ⊗[R] A :=
  1 ⊗ₜ[R] x - algebraMap C (C ⊗[R] A) (a x)

theorem relativeNodeAmbientDiagonal_translated (a : A →ₐ[R] C) (x : A) :
    relativeNodeAmbientDiagonal a (relativeNodeAmbientTranslatedCoordinate a x) = 0 := by
  rw [relativeNodeAmbientTranslatedCoordinate, map_sub, relativeNodeAmbientDiagonal_tmul, one_mul,
    (relativeNodeAmbientDiagonal a).commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]

end Diagonal

/-- The actual base-changed ambient differential basis on the translated coordinates. -/
def relativeNodeAmbientDiagonalBasis {R A C : Type*} [CommRing R] [CommRing A] [CommRing C]
    [Algebra R A] [Algebra R C] (b : Basis (Fin 2) A Ω[A⁄R]) :
    Basis (Fin 2) (C ⊗[R] A) Ω[(C ⊗[R] A)⁄C] := by
  let : Algebra A (C ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  exact (b.baseChange (C ⊗[R] A)).map
    (KaehlerDifferential.tensorKaehlerEquiv R C A (C ⊗[R] A))

/-- Translating by the actual section values preserves the two prescribed ambient differentials. -/
theorem relativeNodeAmbientDiagonalBasis_apply {R A C : Type*} [CommRing R] [CommRing A] [CommRing C]
    [Algebra R A] [Algebra R C] (a : A →ₐ[R] C)
    (b : Basis (Fin 2) A Ω[A⁄R]) (w : Fin 2 → A)
    (hb : ∀ i, b i = KaehlerDifferential.D R A (w i)) (i : Fin 2) :
    relativeNodeAmbientDiagonalBasis (C := C) b i =
      KaehlerDifferential.D C (C ⊗[R] A) (relativeNodeAmbientTranslatedCoordinate a (w i)) := by
  let : Algebra A (C ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  rw [relativeNodeAmbientDiagonalBasis, Basis.map_apply, Basis.baseChange_apply, hb,
    KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul, relativeNodeAmbientTranslatedCoordinate,
    map_sub, Derivation.map_algebraMap, sub_zero]
  rfl

/-- The coordinate derivations of the changed ambient equation are the literal base changes of the original derivatives. -/
theorem relativeNodeAmbientDiagonalDerivative_tmul {R A C : Type*} [CommRing R] [CommRing A] [CommRing C]
    [Algebra R A] [Algebra R C] (b : Basis (Fin 2) A Ω[A⁄R]) (g : A) (i : Fin 2) :
    relativeNodeCoordinateDerivation (relativeNodeAmbientDiagonalBasis (C := C) b) i (1 ⊗ₜ[R] g) =
      1 ⊗ₜ[R] relativeNodeCoordinateDerivation b i g := by
  let : Algebra A (C ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  let Q := C ⊗[R] A
  let e := KaehlerDifferential.tensorKaehlerEquiv R C A Q
  change (((b.baseChange Q).map e).repr (KaehlerDifferential.D C Q (1 ⊗ₜ[R] g))) i = _
  have hDiff : KaehlerDifferential.D C Q (1 ⊗ₜ[R] g) =
      e ((1 : Q) ⊗ₜ[A] KaehlerDifferential.D R A g) := by
    rw [KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul]
    rfl
  rw [hDiff, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  rfl

/-- On the actual diagonal of the critical base, both first derivatives of the changed original equation vanish. -/
theorem relativeNodeAmbientCriticalDiagonal_derivative {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (b : Basis (Fin 2) A Ω[A⁄R]) (g : A) (i : Fin 2) :
    let I : Ideal A := Ideal.span (Set.range fun j => relativeNodeCoordinateDerivation b j g)
    let C := A ⧸ I
    let a : A →ₐ[R] C := Ideal.Quotient.mkₐ R I
    relativeNodeAmbientDiagonal a
      (relativeNodeCoordinateDerivation (relativeNodeAmbientDiagonalBasis (C := C) b) i (1 ⊗ₜ[R] g)) = 0 := by
  intro I C a
  rw [relativeNodeAmbientDiagonalDerivative_tmul, relativeNodeAmbientDiagonal_tmul, one_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))

end WP.AlgebraicGeometry
