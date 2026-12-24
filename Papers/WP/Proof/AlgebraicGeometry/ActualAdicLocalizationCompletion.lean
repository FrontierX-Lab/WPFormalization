import Papers.WP.Proof.AlgebraicGeometry.RelativeAdicCompletionMap

/-! Completing at an actual maximal ideal agrees with completing the corresponding local ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion IsLocalRing IsLocalization.AtPrime

namespace WP.AlgebraicGeometry

/-- Evaluation in the actual adic completion respects the original quotient transition. -/
theorem actualAdicCompletion_eval_factorPow {R : Type} [CommRing R] (I : Ideal R) {i j : ℕ}
    (hij : i ≤ j) (a : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hij (evalₐ I j a) = evalₐ I i a := by
  induction a using AdicCompletion.induction_on with
  | h s =>
    simp only [evalₐ_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
    apply Ideal.Quotient.eq.mpr
    exact sub_mem_comm_iff.mp (by
      simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using s.property hij)

variable {R : Type} [CommRing R] (p : Ideal R) [p.IsMaximal]
    (S : Type) [CommRing S] [Algebra R S] [IsLocalRing S] [IsLocalization.AtPrime S p]

private abbrev f := algebraMap R S
private abbrev q := maximalIdeal S

private theorem map_le : p.map (f S) ≤ q S := (map_eq_maximalIdeal p S).le

private abbrev forward := adicCompletionMap_of_map_le (f S) p (q S) (map_le p S)

private theorem forward_eval (n : ℕ) (a : AdicCompletion p R) :
    evalₐ (q S) n (forward p S a) = equivQuotMaximalIdealPow p S n (evalₐ p n a) := by
  rw [adicCompletionMap_of_map_le_eval]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (evalₐ p n a)
  rw [← hr, Ideal.quotientMap_mk, equivQuotMaximalIdealPow_apply_mk]

private theorem quotient_compatible {i j : ℕ} (hij : i ≤ j) (a : R ⧸ p ^ j) :
    equivQuotMaximalIdealPow p S i (Ideal.Quotient.factorPow p hij a) =
      Ideal.Quotient.factorPow (q S) hij (equivQuotMaximalIdealPow p S j a) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp only [equivQuotMaximalIdealPow_apply_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]

private def backwardLevel (n : ℕ) : AdicCompletion (q S) S →+* R ⧸ p ^ n :=
  ((equivQuotMaximalIdealPow p S n).symm.toAlgHom.toRingHom).comp (evalₐ (q S) n).toRingHom

private theorem backward_compatible {i j : ℕ} (hij : i ≤ j) :
    (Ideal.Quotient.factorPow p hij).comp (backwardLevel p S j) = backwardLevel p S i := by
  ext a : 1
  apply (equivQuotMaximalIdealPow p S i).injective
  change equivQuotMaximalIdealPow p S i (Ideal.Quotient.factorPow p hij
    ((equivQuotMaximalIdealPow p S j).symm (evalₐ (q S) j a))) =
      equivQuotMaximalIdealPow p S i ((equivQuotMaximalIdealPow p S i).symm (evalₐ (q S) i a))
  rw [quotient_compatible p S hij, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
    actualAdicCompletion_eval_factorPow]

private abbrev backward :=
  liftRingHom p (backwardLevel p S) (backward_compatible p S)

set_option maxHeartbeats 2500000 in
-- Compare the literal local quotient equivalences at every level.
private theorem forward_bijective : Function.Bijective (forward p S) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    apply ext_evalₐ
    intro n
    apply (equivQuotMaximalIdealPow p S n).injective
    rw [← forward_eval, ← forward_eval, hab]
  · intro b
    refine ⟨backward p S b, ?_⟩
    apply ext_evalₐ
    intro n
    rw [forward_eval, backward, evalₐ_liftRingHom]
    exact (equivQuotMaximalIdealPow p S n).apply_symm_apply _

/-- The map of actual completions induced by the localization at a maximal
ideal is an isomorphism, using the original ring map. -/
def actualAdicLocalizationCompletionIso :
    AdicCompletion p R ≃+* AdicCompletion (q S) S :=
  RingEquiv.ofBijective (forward p S) (forward_bijective p S)

end WP.AlgebraicGeometry
