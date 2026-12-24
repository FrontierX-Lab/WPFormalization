import Papers.WP.Proof.AlgebraicGeometry.ActualAdicLocalizationCompletion

/-! Actual adic maps can be inverted using the original compatible finite quotients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion

namespace WP.AlgebraicGeometry

variable {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map f ≤ J)

private theorem pow_le (h : I.map f ≤ J) (n : ℕ) : I ^ n ≤ (J ^ n).comap f := by
  apply Ideal.map_le_iff_le_comap.mp
  rw [Ideal.map_pow]
  exact Ideal.pow_right_mono h n

private abbrev forth (n : ℕ) := Ideal.quotientMap (J ^ n) f (pow_le f I J h n)

variable (hf : Function.Surjective f) (hRev : ∀ n : ℕ, (J ^ n).comap f ≤ I ^ n)

private def E (n : ℕ) : R ⧸ I ^ n ≃+* S ⧸ J ^ n :=
  RingEquiv.ofBijective (forth f I J h n)
    ⟨Ideal.quotientMap_injective' (hRev n), Ideal.quotientMap_surjective hf⟩

private theorem eval_forth (n : ℕ) (x : AdicCompletion I R) :
    evalₐ J n (adicCompletionMap_of_map_le f I J h x) = E f I J h hf hRev n (evalₐ I n x) :=
  adicCompletionMap_of_map_le_eval f I J h n x

private theorem compatible {i j : ℕ} (hij : i ≤ j) (x : R ⧸ I ^ j) :
    E f I J h hf hRev i (Ideal.Quotient.factorPow I hij x) =
      Ideal.Quotient.factorPow J hij (E f I J h hf hRev j x) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  change forth f I J h i (Ideal.Quotient.factorPow I hij (Ideal.Quotient.mk _ r)) =
    Ideal.Quotient.factorPow J hij (forth f I J h j (Ideal.Quotient.mk _ r))
  rw [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]

private abbrev back (n : ℕ) : AdicCompletion J S →+* R ⧸ I ^ n :=
  (E f I J h hf hRev n).symm.toRingHom.comp (evalₐ J n).toRingHom

private theorem back_compatible {i j : ℕ} (hij : i ≤ j) :
    (Ideal.Quotient.factorPow I hij).comp (back f I J h hf hRev j) = back f I J h hf hRev i := by
  ext x : 1
  apply (E f I J h hf hRev i).injective
  change E f I J h hf hRev i (Ideal.Quotient.factorPow I hij
    ((E f I J h hf hRev j).symm (evalₐ J j x))) =
      E f I J h hf hRev i ((E f I J h hf hRev i).symm (evalₐ J i x))
  rw [compatible, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
    actualAdicCompletion_eval_factorPow]

include hf hRev in
/-- A surjective original ring map that reflects every adic power induces a bijection
on the original completions. -/
theorem actualAdicCompletionMap_bijective_of_quotients :
    Function.Bijective (adicCompletionMap_of_map_le f I J h) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply AdicCompletion.ext_evalₐ
    intro n
    apply (E f I J h hf hRev n).injective
    rw [← eval_forth, ← eval_forth, hxy]
  · intro y
    let k := liftRingHom I (back f I J h hf hRev) (back_compatible f I J h hf hRev)
    refine ⟨k y, ?_⟩
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [eval_forth f I J h hf hRev, show evalₐ I n (k y) = back f I J h hf hRev n y from
      evalₐ_liftRingHom I (back f I J h hf hRev) (back_compatible f I J h hf hRev) n y]
    exact (E f I J h hf hRev n).apply_symm_apply _

end WP.AlgebraicGeometry
