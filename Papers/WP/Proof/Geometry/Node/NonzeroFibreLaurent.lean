import Papers.WP.Proof.Geometry.Node.NodeFibreAtScalar

/-! The actual nonzero tensor fibre, with both geometric coordinates and
both canonical base-change inclusions identified in the Laurent model. -/
noncomputable section
namespace WP.Geometry.NodeFibreAt
open Polynomial NodeSmoothing NodeAlgebra TensorProduct
open scoped Polynomial.Bivariate TensorProduct WP.Geometry.NodeBaseChange

variable (K : Type*) [Field K]

def planeLaurentHom (c : K) (hc : c ≠ 0) : K[X][Y] →ₐ[K] LaurentPolynomial K :=
  (Hyperbola.quotientLaurentEquiv K c hc).toAlgHom.comp
    (Ideal.Quotient.mkₐ K (Hyperbola.equationIdeal K c))

@[simp] theorem planeLaurentHom_x (c : K) (hc : c ≠ 0) :
    planeLaurentHom K c hc (innerX K) = LaurentPolynomial.T 1 :=
  Hyperbola.quotientLaurentEquiv_x K c hc

@[simp] theorem planeLaurentHom_y (c : K) (hc : c ≠ 0) :
    planeLaurentHom K c hc (outerY K) = LaurentPolynomial.C c * LaurentPolynomial.T (-1) :=
  Hyperbola.quotientLaurentEquiv_y K c hc

def tensorLaurentEquiv (c : K) (hc : c ≠ 0) :
    letI : Algebra K[X] K := scalarAlgebra K c
    letI : Module K[X] K := (scalarAlgebra K c).toModule
    letI : SMul K[X] K := (scalarAlgebra K c).toSMul
    K[X][Y] ⊗[K[X]] K ≃ₐ[K] LaurentPolynomial K := by
  let : Algebra K[X] K := scalarAlgebra K c
  let : Module K[X] K := (scalarAlgebra K c).toModule
  let : SMul K[X] K := (scalarAlgebra K c).toSMul
  exact (tensorFibreEquiv K c).trans (Hyperbola.quotientLaurentEquiv K c hc)

theorem tensorLaurentEquiv_apply (c : K) (hc : c ≠ 0)
    (z : (letI : Module K[X] K := (scalarAlgebra K c).toModule; K[X][Y] ⊗[K[X]] K)) :
    letI : Algebra K[X] K := scalarAlgebra K c
    letI : Module K[X] K := (scalarAlgebra K c).toModule
    letI : SMul K[X] K := (scalarAlgebra K c).toSMul
    tensorLaurentEquiv K c hc z =
      Hyperbola.quotientLaurentEquiv K c hc (tensorFibreEquiv K c z) := by
  let : Algebra K[X] K := scalarAlgebra K c
  let : Module K[X] K := (scalarAlgebra K c).toModule
  let : SMul K[X] K := (scalarAlgebra K c).toSMul
  exact AlgEquiv.trans_apply (tensorFibreEquiv K c)
    (Hyperbola.quotientLaurentEquiv K c hc) z

theorem tensorLaurentEquiv_tmul (c : K) (hc : c ≠ 0) (f : K[X][Y]) (a : K) :
    letI : Algebra K[X] K := scalarAlgebra K c
    letI : Module K[X] K := (scalarAlgebra K c).toModule
    letI : SMul K[X] K := (scalarAlgebra K c).toSMul
    tensorLaurentEquiv K c hc (f ⊗ₜ[K[X]] a) =
      algebraMap K (LaurentPolynomial K) a * planeLaurentHom K c hc f := by
  let : Algebra K[X] K := scalarAlgebra K c
  let : Module K[X] K := (scalarAlgebra K c).toModule
  let : SMul K[X] K := (scalarAlgebra K c).toSMul
  calc
    _ = Hyperbola.quotientLaurentEquiv K c hc
        (Ideal.Quotient.mk (Hyperbola.equationIdeal K c) (C (C a) * f)) :=
      (tensorLaurentEquiv_apply K c hc _).trans
        (congrArg (Hyperbola.quotientLaurentEquiv K c hc) (tensorFibreEquiv_tmul K c f a))
    _ = planeLaurentHom K c hc (C (C a) * f) := rfl
    _ = planeLaurentHom K c hc (C (C a)) * planeLaurentHom K c hc f :=
      map_mul (planeLaurentHom K c hc) _ _
    _ = _ := congrArg (fun b => b * planeLaurentHom K c hc f)
      ((planeLaurentHom K c hc).commutes a)

theorem tensorLaurentEquiv_comp_left (c : K) (hc : c ≠ 0) :
    letI : Algebra K[X] K := scalarAlgebra K c
    letI : Module K[X] K := (scalarAlgebra K c).toModule
    letI : SMul K[X] K := (scalarAlgebra K c).toSMul
    (tensorLaurentEquiv K c hc).toRingHom.comp
      (Algebra.TensorProduct.includeLeftRingHom : K[X][Y] →+* K[X][Y] ⊗[K[X]] K) =
      (planeLaurentHom K c hc).toRingHom := by
  let : Algebra K[X] K := scalarAlgebra K c
  let : Module K[X] K := (scalarAlgebra K c).toModule
  let : SMul K[X] K := (scalarAlgebra K c).toSMul
  apply RingHom.ext
  intro f
  change tensorLaurentEquiv K c hc (f ⊗ₜ[K[X]] (1 : K)) = _
  rw [tensorLaurentEquiv_tmul]
  simp only [map_one, one_mul]
  rfl

theorem tensorLaurentEquiv_comp_right (c : K) (hc : c ≠ 0) :
    letI : Algebra K[X] K := scalarAlgebra K c
    letI : Module K[X] K := (scalarAlgebra K c).toModule
    letI : SMul K[X] K := (scalarAlgebra K c).toSMul
    (tensorLaurentEquiv K c hc).toRingHom.comp
      (Algebra.TensorProduct.includeRight : K →ₐ[K[X]] K[X][Y] ⊗[K[X]] K).toRingHom =
      algebraMap K (LaurentPolynomial K) := by
  let : Algebra K[X] K := scalarAlgebra K c
  let : Module K[X] K := (scalarAlgebra K c).toModule
  let : SMul K[X] K := (scalarAlgebra K c).toSMul
  apply RingHom.ext
  intro a
  change tensorLaurentEquiv K c hc ((1 : K[X][Y]) ⊗ₜ[K[X]] a) = _
  rw [tensorLaurentEquiv_tmul]
  simp only [map_one, mul_one]

end WP.Geometry.NodeFibreAt
