import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechTripleNormalizedCriterion

/-! A normalized triple comparison is determined by its actual pair
coefficients and the remaining free scalar. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]

local notation "P" => S ⊗[R] A
local notation "Q" => S ⊗[R] P
local notation "swap" => exchangeFirstTwo (R := R) (S := S) (A := A)

private theorem tripleMap_ext (f g : Q →+* Q)
    (pair : ∀ x : P, f ((1 : S) ⊗ₜ[R] x) = g ((1 : S) ⊗ₜ[R] x))
    (scalar : ∀ s : S, f (s ⊗ₜ[R] (1 : P)) = g (s ⊗ₜ[R] (1 : P))) : f = g := by
  apply RingHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul s x =>
    have h : s ⊗ₜ[R] x = (s ⊗ₜ[R] (1 : P)) * ((1 : S) ⊗ₜ[R] x) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h, map_mul, map_mul, pair, scalar]

private abbrev extendPair (θ : P ≃ₐ[R] P) :=
  Algebra.TensorProduct.map (AlgHom.id S S) θ.toAlgHom

/-- If the three literal triple comparisons match the original pair
comparison on its two factors, and transport the remaining original
scalar to its specified position, their exact cocycle is the affine
algebra descent cocycle. -/
theorem normalizedTriple_cocycle_of_pair_and_freeScalar (θ : P ≃ₐ[R] P)
    (c₁₂ c₂₃ c₁₃ : Q →+* Q) (hc : c₂₃.comp c₁₂ = c₁₃)
    (pair₁₂ : ∀ x : P, c₁₂ (swap ((1 : S) ⊗ₜ[R] x)) = swap ((1 : S) ⊗ₜ[R] θ x))
    (pair₂₃ : ∀ x : P, c₂₃ ((1 : S) ⊗ₜ[R] x) = (1 : S) ⊗ₜ[R] θ x)
    (pair₁₃ : ∀ x : P, c₁₃ ((1 : S) ⊗ₜ[R] x) = swap ((1 : S) ⊗ₜ[R] θ x))
    (free₁₂ : ∀ s : S, c₁₂ (swap (s ⊗ₜ[R] (1 : P))) = swap (s ⊗ₜ[R] (1 : P)))
    (free₂₃ : ∀ s : S, c₂₃ (s ⊗ₜ[R] (1 : P)) = s ⊗ₜ[R] (1 : P))
    (free₁₃ : ∀ s : S, c₁₃ (s ⊗ₜ[R] (1 : P)) = swap (s ⊗ₜ[R] (1 : P))) (z : Q) :
    swap (extendPair θ (swap (extendPair θ z))) = extendPair θ (swap z) := by
  let L := (extendPair θ).toRingHom
  have hPair (x : P) : L ((1 : S) ⊗ₜ[R] x) = (1 : S) ⊗ₜ[R] θ x :=
    Algebra.TensorProduct.map_tmul _ _ _ _
  have hFree (s : S) : L (s ⊗ₜ[R] (1 : P)) = s ⊗ₜ[R] (1 : P) := by
    change extendPair θ (s ⊗ₜ[R] (1 : P)) = _
    simp only [extendPair, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  have h₁₂ : c₁₂.comp (swap).toRingHom = (swap).toRingHom.comp L := by
    apply tripleMap_ext
    · intro x
      change c₁₂ (swap ((1 : S) ⊗ₜ[R] x)) = swap (L ((1 : S) ⊗ₜ[R] x))
      rw [hPair, pair₁₂]
    · intro s
      change c₁₂ (swap (s ⊗ₜ[R] (1 : P))) = swap (L (s ⊗ₜ[R] (1 : P)))
      rw [hFree, free₁₂]
  have h₂₃ : c₂₃ = L := tripleMap_ext _ _
    (fun x => (pair₂₃ x).trans (hPair x).symm) (fun s => (free₂₃ s).trans (hFree s).symm)
  have h₁₃ : c₁₃ = (swap).toRingHom.comp L := tripleMap_ext _ _
    (fun x => (pair₁₃ x).trans (congrArg swap (hPair x)).symm)
    (fun s => (free₁₃ s).trans (congrArg swap (hFree s)).symm)
  refine normalizedTriple_of_orderedComparisons θ c₁₂ c₂₃ c₁₃ hc ?_ ?_ ?_ z
  · intro x
    have h := DFunLike.congr_fun h₁₂ (swap x)
    change c₁₂ (swap (swap x)) = swap (L (swap x)) at h
    rw [exchangeFirstTwo_involutive] at h
    exact h
  · intro x
    exact DFunLike.congr_fun h₂₃ x
  · intro x
    exact DFunLike.congr_fun h₁₃ x

end WP.AlgebraicGeometry.AffineDescent.AffineCech
