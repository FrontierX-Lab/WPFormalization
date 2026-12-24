import Papers.WP.Proof.Geometry.Node.HyperbolaLaurentAlgebra
import Papers.WP.Proof.Geometry.Node.NodeBaseChangeScalars
import Mathlib.RingTheory.TensorProduct.Maps

/-! Actual base change along evaluation T ↦ c. The scalar value c is data,
so its algebra/module structures are explicit local constructions, not
uninferable global instances. The left factor uses the unchanged XY map.
-/
noncomputable section
namespace WP.Geometry.NodeFibreAt
open Polynomial NodeSmoothing TensorProduct
open scoped Polynomial.Bivariate TensorProduct WP.Geometry.NodeBaseChange

variable (K : Type*) [Field K]

abbrev scalarAlgebra (c : K) : Algebra K[X] K := (Polynomial.aeval c).toRingHom.toAlgebra
def scalarIdeal (c : K) : Ideal K[X] := Ideal.span {X - C c}

theorem map_scalarIdeal (c : K) :
    (scalarIdeal K c).map (algebraMap K[X] K[X][Y]) = Hyperbola.equationIdeal K c := by
  simp [scalarIdeal, Ideal.map_span, Set.image_singleton, Hyperbola.equationIdeal,
    Hyperbola.equation, parameterMap, Polynomial.algebraMap_eq]

def scalarQuotientEquiv (c : K) :
    letI : Algebra K[X] K := scalarAlgebra K c
    (K[X] ⧸ scalarIdeal K c) ≃ₐ[K[X]] K := by
  let : Algebra K[X] K := scalarAlgebra K c
  have hker : RingHom.ker (Algebra.ofId K[X] K).toRingHom = scalarIdeal K c := by
    change RingHom.ker (Polynomial.aeval c).toRingHom = _
    have he : (Polynomial.aeval c : K[X] →ₐ[K] K).toRingHom = Polynomial.evalRingHom c :=
      Polynomial.coe_aeval_eq_evalRingHom c
    rw [he]
    exact Polynomial.ker_evalRingHom c
  exact (Ideal.quotientEquivAlgOfEq K[X] hker.symm).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (f := Algebra.ofId K[X] K)
      (g := Polynomial.C) (by intro a; change Polynomial.aeval c (C a) = a; simp))

def quotientToTensor (c : K) :
    letI : Algebra K[X] K := scalarAlgebra K c
    letI : Module K[X] K := (scalarAlgebra K c).toModule
    letI : SMul K[X] K := (scalarAlgebra K c).toSMul
    Hyperbola.CoordinateRing K c ≃ₐ[K[X][Y]] K[X][Y] ⊗[K[X]] K := by
  let : Algebra K[X] K := scalarAlgebra K c
  let : Module K[X] K := (scalarAlgebra K c).toModule
  let : SMul K[X] K := (scalarAlgebra K c).toSMul
  exact (Ideal.quotientEquivAlgOfEq K[X][Y] (map_scalarIdeal K c).symm).trans
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot K[X][Y] (scalarIdeal K c)).trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : K[X][Y] ≃ₐ[K[X][Y]] K[X][Y])
        (scalarQuotientEquiv K c)))

theorem quotientToTensor_mk (c : K) (f : K[X][Y]) :
    letI : Algebra K[X] K := scalarAlgebra K c
    letI : Module K[X] K := (scalarAlgebra K c).toModule
    letI : SMul K[X] K := (scalarAlgebra K c).toSMul
    quotientToTensor K c (Ideal.Quotient.mk (Hyperbola.equationIdeal K c) f) =
      f ⊗ₜ[K[X]] (1 : K) := by
  let : Algebra K[X] K := scalarAlgebra K c
  let : Module K[X] K := (scalarAlgebra K c).toModule
  let : SMul K[X] K := (scalarAlgebra K c).toSMul
  simp [quotientToTensor, scalarQuotientEquiv, Algebra.TensorProduct.congr_apply]

def tensorFibreEquiv (c : K) :
    letI : Algebra K[X] K := scalarAlgebra K c
    letI : Module K[X] K := (scalarAlgebra K c).toModule
    letI : SMul K[X] K := (scalarAlgebra K c).toSMul
    K[X][Y] ⊗[K[X]] K ≃ₐ[K] Hyperbola.CoordinateRing K c := by
  let : Algebra K[X] K := scalarAlgebra K c
  let : Module K[X] K := (scalarAlgebra K c).toModule
  let : SMul K[X] K := (scalarAlgebra K c).toSMul
  exact (quotientToTensor K c).symm.restrictScalars K

theorem tensorFibreEquiv_tmul (c : K) (f : K[X][Y]) (a : K) :
    letI : Algebra K[X] K := scalarAlgebra K c
    letI : Module K[X] K := (scalarAlgebra K c).toModule
    letI : SMul K[X] K := (scalarAlgebra K c).toSMul
    tensorFibreEquiv K c (f ⊗ₜ[K[X]] a) =
      Ideal.Quotient.mk (Hyperbola.equationIdeal K c) (C (C a) * f) := by
  let : Algebra K[X] K := scalarAlgebra K c
  let : Module K[X] K := (scalarAlgebra K c).toModule
  let : SMul K[X] K := (scalarAlgebra K c).toSMul
  change (quotientToTensor K c).symm (f ⊗ₜ[K[X]] a) = _
  apply (quotientToTensor K c).injective
  rw [AlgEquiv.apply_symm_apply, quotientToTensor_mk]
  have h : ((C a) • f) ⊗ₜ[K[X]] (1 : K) = f ⊗ₜ[K[X]] ((C a) • (1 : K)) :=
    Quotient.sound' <| AddConGen.Rel.of _ _ <| TensorProduct.Eqv.of_smul (C a) f (1 : K)
  simp only [Algebra.smul_def, NodeBaseChange.parameter_algebraMap] at h
  change (parameterMap K (C a) * f) ⊗ₜ[K[X]] (1 : K) =
    f ⊗ₜ[K[X]] (Polynomial.aeval c (C a) * 1) at h
  simpa [parameterMap, Polynomial.algebraMap_eq] using h.symm

end WP.Geometry.NodeFibreAt
