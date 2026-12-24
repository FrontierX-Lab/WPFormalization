import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeAffineFibreUnramifiedCoordinates
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeUnramifiedAtOfQuotient
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeSmoothAmbient

/-! The actual affine split fibre supplies the actual relative smooth ambient algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000

open Algebra

namespace WP.AlgebraicGeometry

/-- The original fibre chart's two exact coordinates lift, and an actual neighborhood of its original point embeds in a standard étale binary ambient algebra. -/
theorem relativeNodeAmbient_from_originalAffineFibre
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] [FiniteType R B]
    (m : Ideal R) (q : Ideal B) [q.IsPrime] (hq : m.map (algebraMap R B) ≤ q) :
    let J := m.map (algebraMap R B)
    let K := R ⧸ m
    let N := RelativeNodeBinaryFibreRing K
    let B₀ := B ⧸ J
    ∀ [Algebra N B₀] [IsScalarTower R N B₀] [FormallyEtale N B₀],
      ∃ w : Fin 2 → B,
        (∀ i, Ideal.Quotient.mk J (w i) = algebraMap N B₀ (Ideal.Quotient.mk _ (MvPolynomial.X i))) ∧
        let P := MvPolynomial (Fin 2) R
        letI : Algebra P B := (MvPolynomial.aeval w).toRingHom.toAlgebra
        ∃ d ∉ q, ∃ (E : StandardEtalePair P)
          (φ : E.Ring →ₐ[P] Localization.Away d), Function.Surjective φ := by
  intro J K N B₀ _ _ _
  let w₀ : Fin 2 → B₀ := fun i => algebraMap N B₀ (Ideal.Quotient.mk _ (MvPolynomial.X i))
  have h : ∀ i, ∃ x : B, Ideal.Quotient.mk J x = w₀ i :=
    fun i => Ideal.Quotient.mk_surjective (w₀ i)
  choose w hw using h
  refine ⟨w, hw, ?_⟩
  let P := MvPolynomial (Fin 2) R
  let a : P →ₐ[R] B := MvPolynomial.aeval w
  let a₀ : P →ₐ[R] B₀ := MvPolynomial.aeval w₀
  let aAlg := a.toRingHom.toAlgebra
  let : Algebra P B := aAlg
  let : SMul P B := aAlg.toSMul
  let : IsScalarTower R P B := IsScalarTower.of_algebraMap_eq (R := R) (S := P) (A := B)
    fun r => (a.commutes r).symm
  let : FiniteType P B := FiniteType.of_restrictScalars_finiteType R P B
  have hA : (Ideal.Quotient.mkₐ R J).comp a = a₀ := by
    apply MvPolynomial.algHom_ext
    intro i
    change (Ideal.Quotient.mkₐ R J) (MvPolynomial.aeval w (MvPolynomial.X i)) =
      MvPolynomial.aeval w₀ (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact hw i
  have hA' : algebraMap P B₀ = a₀.toRingHom := congrArg AlgHom.toRingHom hA
  have hUnr₀ : (algebraMap P B₀).FormallyUnramified := by
    rw [hA']
    exact relativeNodeAffineFibre_unramifiedCoordinates
      (show Function.Surjective (algebraMap R K) from Ideal.Quotient.mk_surjective)
  let : FormallyUnramified P B₀ := RingHom.formallyUnramified_algebraMap.mp hUnr₀
  let I := m.map (algebraMap R P)
  have hI : I.map (algebraMap P B) = J := by
    change (m.map (algebraMap R P)).map (algebraMap P B) = m.map (algebraMap R B)
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R P B]
  let : FormallyUnramified P (B ⧸ I.map (algebraMap P B)) :=
    FormallyUnramified.of_equiv (Ideal.quotientEquivAlgOfEq P hI.symm)
  let : IsUnramifiedAt P q := relativeNodeIsUnramifiedAt_of_quotient I q (hI.symm ▸ hq)
  exact relativeNodeSmoothAmbient_of_isUnramifiedAt q

end WP.AlgebraicGeometry
