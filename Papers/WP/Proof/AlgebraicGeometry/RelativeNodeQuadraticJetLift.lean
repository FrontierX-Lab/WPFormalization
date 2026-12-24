import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeQuadraticJet

/-! Mapping the original smooth ambient algebra into its actual binary quadratic jet. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra

namespace WP.AlgebraicGeometry

/-- A point of the original ambient algebra whose two polynomial coordinates vanish has an exact lift to the binary quadratic jet preserving the two actual coordinates. -/
theorem relativeNodeQuadraticJet_exists_lift
    {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (w : Fin 2 → A) (p : A →ₐ[K] K) (hp : ∀ i, p (w i) = 0) :
    letI : Algebra (MvPolynomial (Fin 2) K) A := (MvPolynomial.aeval w).toRingHom.toAlgebra
    FormallySmooth (MvPolynomial (Fin 2) K) A →
      ∃ f : A →ₐ[K] RelativeNodeQuadraticJet K,
        (relativeNodeQuadraticJetEvaluate K).comp f = p ∧
        ∀ i, f (w i) = Ideal.Quotient.mk _ (MvPolynomial.X i) := by
  intro hSmooth
  let P := MvPolynomial (Fin 2) K
  let Q := RelativeNodeQuadraticJet K
  let a : P →ₐ[K] A := MvPolynomial.aeval w
  let z : P →ₐ[K] K := MvPolynomial.aeval (fun _ : Fin 2 => (0 : K))
  let : Algebra P A := a.toRingHom.toAlgebra
  let : Algebra P K := z.toRingHom.toAlgebra
  let : IsScalarTower K P A := IsScalarTower.of_algebraMap_eq fun c => (a.commutes c).symm
  let : IsScalarTower K P K := IsScalarTower.of_algebraMap_eq fun c => (z.commutes c).symm
  let : FormallySmooth P A := hSmooth
  have hpComm : p.comp a = z := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X, a, z] using hp i
  let pP : A →ₐ[P] K :=
    { __ := p.toRingHom
      commutes' := AlgHom.congr_fun hpComm }
  let q : Q →ₐ[K] K := relativeNodeQuadraticJetEvaluate K
  let qP : Q →ₐ[P] K :=
    { __ := q.toRingHom
      commutes' := fun t => by
        change q (Ideal.Quotient.mk _ t) = z t
        calc
          _ = MvPolynomial.constantCoeff t := relativeNodeQuadraticJetEvaluate_mk t
          _ = z t := by
            change MvPolynomial.constantCoeff t = MvPolynomial.aeval (fun _ : Fin 2 => (0 : K)) t
            simp }
  have hSurj : Function.Surjective qP := fun t => ⟨algebraMap K Q t, q.commutes t⟩
  have hNil : IsNilpotent (RingHom.ker qP.toRingHom) := relativeNodeQuadraticJetEvaluate_ker_nilpotent K
  let f := FormallySmooth.liftOfSurjective pP qP hSurj hNil
  refine ⟨f.restrictScalars K, ?_, ?_⟩
  · ext t
    exact FormallySmooth.liftOfSurjective_apply pP qP hSurj hNil t
  · intro i
    have h := f.commutes (MvPolynomial.X i)
    change f (a (MvPolynomial.X i)) = Ideal.Quotient.mk _ (MvPolynomial.X i) at h
    change f (w i) = Ideal.Quotient.mk _ (MvPolynomial.X i)
    rw [show a (MvPolynomial.X i) = w i from MvPolynomial.aeval_X w i] at h
    exact h

end WP.AlgebraicGeometry
