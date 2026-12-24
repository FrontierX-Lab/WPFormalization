import Papers.WP.Proof.AlgebraicGeometry.AffineAlgebraEffectiveDescent

/-! Translate the normalized triple comparisons with ordered free factors
to the tensor equation of affine Čech descent. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A]

private abbrev forwardExtension (θ : S ⊗[R] A ≃ₐ[R] S ⊗[R] A) :=
  Algebra.TensorProduct.map (AlgHom.id S S) θ.toAlgHom

/-- Exchanging the first two original free scalars twice fixes every triple coefficient. -/
theorem exchangeFirstTwo_involutive (z : S ⊗[R] (S ⊗[R] A)) :
    exchangeFirstTwo (exchangeFirstTwo z) = z := by
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul s u =>
    induction u using TensorProduct.inductionOn with
    | add v w hv hw => simp only [TensorProduct.tmul_add, map_add, hv, hw]
    | tmul t x => rw [exchangeFirstTwo_tmul, exchangeFirstTwo_tmul]

/-- Interpreting the three actual comparisons in increasing order of
the free scalar factors gives the triple equation used by affine descent. -/
theorem normalizedTriple_of_orderedComparisons (θ : S ⊗[R] A ≃ₐ[R] S ⊗[R] A)
    (c₁₂ c₂₃ c₁₃ : (S ⊗[R] (S ⊗[R] A)) →+* (S ⊗[R] (S ⊗[R] A)))
    (hc : c₂₃.comp c₁₂ = c₁₃)
    (h₁₂ : ∀ z, c₁₂ z =
      exchangeFirstTwo (forwardExtension θ (exchangeFirstTwo z)))
    (h₂₃ : ∀ z, c₂₃ z = forwardExtension θ z)
    (h₁₃ : ∀ z, c₁₃ z = exchangeFirstTwo (forwardExtension θ z))
    (z : S ⊗[R] (S ⊗[R] A)) :
    exchangeFirstTwo (forwardExtension θ (exchangeFirstTwo (forwardExtension θ z))) =
      forwardExtension θ (exchangeFirstTwo z) := by
  have he := DFunLike.congr_fun hc (exchangeFirstTwo z)
  change c₂₃ (c₁₂ (exchangeFirstTwo z)) = c₁₃ (exchangeFirstTwo z) at he
  rw [h₂₃, h₁₂, exchangeFirstTwo_involutive, h₁₃] at he
  have h := congrArg (exchangeFirstTwo (R := R) (S := S) (A := A)) he
  rwa [exchangeFirstTwo_involutive] at h

end WP.AlgebraicGeometry.AffineDescent.AffineCech
