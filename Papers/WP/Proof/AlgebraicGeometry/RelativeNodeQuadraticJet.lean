import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeEtaleCriticalBase
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

/-! The exact coefficient maps of the binary polynomial algebra truncated at order three. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry

/-- The actual binary polynomial algebra modulo cubic terms. -/
abbrev RelativeNodeQuadraticJet (K : Type*) [CommRing K] :=
  MvPolynomial (Fin 2) K ⧸ MvPolynomial.idealOfVars (Fin 2) K ^ 3

/-- Evaluation of the binary polynomial jet at its zero section. -/
def relativeNodeQuadraticJetEvaluate (K : Type*) [CommRing K] :
    RelativeNodeQuadraticJet K →ₐ[K] K :=
  (relativeNodeZeroSectionAlgEquiv K (Fin 2)).toAlgHom.comp
    (Ideal.Quotient.factorₐ K (Ideal.pow_le_self (by decide : (3 : ℕ) ≠ 0)))

/-- The zero-section value of an actual polynomial jet equals its polynomial constant coefficient. -/
theorem relativeNodeQuadraticJetEvaluate_mk {K : Type*} [CommRing K] (f : MvPolynomial (Fin 2) K) :
    relativeNodeQuadraticJetEvaluate K (Ideal.Quotient.mk _ f) = f.constantCoeff := by
  change MvPolynomial.aeval (fun _ : Fin 2 => (0 : K)) f = _
  simp

/-- The third power of the actual binary jet's origin ideal vanishes. -/
theorem relativeNodeQuadraticJetEvaluate_ker_cube (K : Type*) [CommRing K] :
    (RingHom.ker (relativeNodeQuadraticJetEvaluate K).toRingHom) ^ 3 = ⊥ := by
  let I := MvPolynomial.idealOfVars (Fin 2) K
  have hLe : I ^ 3 ≤ I := Ideal.pow_le_self (by decide : (3 : ℕ) ≠ 0)
  let e : (MvPolynomial (Fin 2) K ⧸ I) ≃ₐ[K] K := relativeNodeZeroSectionAlgEquiv K (Fin 2)
  have hKer : RingHom.ker (e.toRingHom.comp (Ideal.Quotient.factor hLe)) =
      RingHom.ker (Ideal.Quotient.factor hLe) :=
    RingHom.ker_comp_of_injective (Ideal.Quotient.factor hLe) (f := e.toRingHom) e.injective
  change (RingHom.ker (e.toRingHom.comp (Ideal.Quotient.factor hLe))) ^ 3 = ⊥
  rw [hKer, Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

/-- The actual binary quadratic jet's origin ideal is nilpotent. -/
theorem relativeNodeQuadraticJetEvaluate_ker_nilpotent (K : Type*) [CommRing K] :
    IsNilpotent (RingHom.ker (relativeNodeQuadraticJetEvaluate K).toRingHom) :=
  ⟨3, relativeNodeQuadraticJetEvaluate_ker_cube K⟩

set_option maxHeartbeats 500000 in
/-- Coefficients of degree at most two descend to the actual quadratic jet quotient. -/
def relativeNodeQuadraticJetCoeff (K : Type*) [CommRing K] (i : Fin 2 →₀ ℕ) (hi : i.degree < 3) :
    RelativeNodeQuadraticJet K →ₗ[K] K := by
  let I : Ideal (MvPolynomial (Fin 2) K) := MvPolynomial.idealOfVars (Fin 2) K ^ 3
  change ((MvPolynomial (Fin 2) K) ⧸ I.restrictScalars K) →ₗ[K] K
  refine (I.restrictScalars K).liftQ (MvPolynomial.lcoeff K i) ?_
  intro f hf
  change f.coeff i = 0
  exact (MvPolynomial.mem_pow_idealOfVars_iff' 3 f).mp hf i hi

/-- The descended coefficient keeps the exact coefficient of the original polynomial. -/
theorem relativeNodeQuadraticJetCoeff_mk {K : Type*} [CommRing K]
    (i : Fin 2 →₀ ℕ) (hi : i.degree < 3) (f : MvPolynomial (Fin 2) K) :
    relativeNodeQuadraticJetCoeff K i hi (Ideal.Quotient.mk _ f) = f.coeff i := rfl

end WP.AlgebraicGeometry
