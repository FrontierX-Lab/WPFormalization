import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeQuadraticJet

/-! The genuine binary quadratic jet over the field at the actual diagonal point. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra

namespace WP.AlgebraicGeometry

/-- The section at the actual residue field lifts into its binary quadratic jet, preserving both original ambient coordinates and every original coefficient. -/
theorem relativeNodeResidueQuadraticJet_exists_lift
    {R K A : Type*} [CommRing R] [CommRing K] [CommRing A] [Algebra R K] [Algebra R A]
    (w : Fin 2 → A) (p : A →ₐ[R] K) (hp : ∀ i, p (w i) = 0) :
    letI : Algebra (MvPolynomial (Fin 2) R) A := (MvPolynomial.aeval w).toRingHom.toAlgebra
    FormallySmooth (MvPolynomial (Fin 2) R) A →
      ∃ f : A →ₐ[R] RelativeNodeQuadraticJet K,
        ((relativeNodeQuadraticJetEvaluate K).restrictScalars R).comp f = p ∧
        ∀ i, f (w i) = Ideal.Quotient.mk _ (MvPolynomial.X i) := by
  intro hSmooth
  let P := MvPolynomial (Fin 2) R
  let Q := RelativeNodeQuadraticJet K
  let a : P →ₐ[R] A := MvPolynomial.aeval w
  let z : P →ₐ[R] K := MvPolynomial.aeval (fun _ : Fin 2 => (0 : K))
  let wQ : Fin 2 → Q := fun i => Ideal.Quotient.mk _ (MvPolynomial.X i)
  let b : P →ₐ[R] Q := MvPolynomial.aeval wQ
  let q : Q →ₐ[R] K := (relativeNodeQuadraticJetEvaluate K).restrictScalars R
  let : Algebra P A := a.toRingHom.toAlgebra
  let : Algebra P K := z.toRingHom.toAlgebra
  let bAlg := b.toRingHom.toAlgebra
  let : Algebra P Q := bAlg
  let : SMul P Q := bAlg.toSMul
  let : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm
  let : IsScalarTower R P K := IsScalarTower.of_algebraMap_eq fun c => (z.commutes c).symm
  let : IsScalarTower R P Q := IsScalarTower.of_algebraMap_eq (R := R) (S := P) (A := Q) fun c => (b.commutes c).symm
  let : FormallySmooth P A := hSmooth
  have hpComm : p.comp a = z := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X, a, z] using hp i
  have hqComm : q.comp b = z := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, b, z, MvPolynomial.aeval_X, wQ]
    change relativeNodeQuadraticJetEvaluate K (Ideal.Quotient.mk _ (MvPolynomial.X i)) = 0
    rw [relativeNodeQuadraticJetEvaluate_mk, MvPolynomial.constantCoeff_X]
  let pP : A →ₐ[P] K := { __ := p.toRingHom, commutes' := AlgHom.congr_fun hpComm }
  let qP : Q →ₐ[P] K := { __ := q.toRingHom, commutes' := AlgHom.congr_fun hqComm }
  have hSurj : Function.Surjective qP := fun t => ⟨algebraMap K Q t, (relativeNodeQuadraticJetEvaluate K).commutes t⟩
  have hNil : IsNilpotent (RingHom.ker qP.toRingHom) := relativeNodeQuadraticJetEvaluate_ker_nilpotent K
  let f := FormallySmooth.liftOfSurjective pP qP hSurj hNil
  refine ⟨f.restrictScalars R, ?_, ?_⟩
  · ext t
    exact FormallySmooth.liftOfSurjective_apply pP qP hSurj hNil t
  · intro i
    have h := f.commutes (MvPolynomial.X i)
    change f (a (MvPolynomial.X i)) = b (MvPolynomial.X i) at h
    change f (w i) = wQ i
    rw [show a (MvPolynomial.X i) = w i from MvPolynomial.aeval_X w i,
      show b (MvPolynomial.X i) = wQ i from MvPolynomial.aeval_X wQ i] at h
    exact h

end WP.AlgebraicGeometry
