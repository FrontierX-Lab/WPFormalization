import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechTriplePairCoordinates
import Papers.WP.Proof.AlgebraicGeometry.AffineAlgebraEffectiveDescent

/-! The actual affine pair coefficient inclusions in the ordered triple
coordinates, on the entire pair coefficient rings. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

local notation "K" => S ⊗[R] S
local notation "K₂" => RightOverlapScalarRing R S
local notation "N" => S ⊗[R] (S ⊗[R] A)

private abbrev insertInner : (S ⊗[R] A) →+* N :=
  (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := S ⊗[R] A)).toRingHom

private abbrev insertOuter : (S ⊗[R] A) →+* N :=
  exchangeFirstTwo.toRingHom.comp (insertInner (R := R) (S := S) (A := A))

omit [Algebra R A] [IsScalarTower R S A] in
private theorem pairCoefficientRingHom_ext {C B : Type} [CommRing C] [CommRing B] [Algebra S C]
    (u : K ≃+* C) (f g : (C ⊗[S] A) →+* B)
    (h : ∀ (s t : S) (x : A), f (u (s ⊗ₜ[R] t) ⊗ₜ[S] x) =
      g (u (s ⊗ₜ[R] t) ⊗ₜ[S] x)) : f = g := by
  apply RingHom.ext
  intro y
  induction y using TensorProduct.inductionOn with
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul k x =>
    obtain ⟨z, rfl⟩ := u.surjective k
    induction z using TensorProduct.inductionOn with
    | add v w hv hw => simp only [map_add, TensorProduct.add_tmul, hv, hw]
    | tmul s t => exact h s t x

/-- Both first-pair inclusions put the surviving pair scalar in the first
free triple position after normalizing the original chart. -/
theorem triplePair₁₂_normalized_inclusions :
    (normalizeTripleFirst (R := R) (S := S) (A := A)).toRingEquiv.toRingHom.comp
        (triplePair₁₂_firstCoefficients (R := R) (S := S) (A := A)).toRingHom =
      insertOuter.comp (normalizeLeftOverlap (R := R) (S := S) (A := A)).toRingEquiv.toRingHom ∧
    (normalizeTripleMiddle (R := R) (S := S) (A := A)).toRingEquiv.toRingHom.comp
        (triplePair₁₂_middleCoefficients (R := R) (S := S) (A := A)).toRingHom =
      insertOuter.comp
        (normalizeRightOverlap (R := R) (S := S) (A := A)).toRingEquiv.toRingHom := by
  constructor
  · apply pairCoefficientRingHom_ext (RingEquiv.refl K)
    intro s t x
    change (normalizeTripleFirst (R := R) (S := S) (A := A))
      ((triplePair₁₂_firstCoefficients (R := R) (S := S) (A := A))
        ((s ⊗ₜ[R] t) ⊗ₜ[S] x)) =
      exchangeFirstTwo ((1 : S) ⊗ₜ[R]
        (normalizeLeftOverlap (R := R) (S := S) (A := A)) ((s ⊗ₜ[R] t) ⊗ₜ[S] x))
    rw [normalizeLeftOverlap_tmul, exchangeFirstTwo_tmul]
    exact (triplePair₁₂_normalized_tmul (R := R) s t x).1
  · apply pairCoefficientRingHom_ext (show K ≃+* K₂ from RingEquiv.refl K)
    intro s t x
    change (normalizeTripleMiddle (R := R) (S := S) (A := A))
          ((triplePair₁₂_middleCoefficients (R := R) (S := S) (A := A))
            ((show K₂ from s ⊗ₜ[R] t) ⊗ₜ[S] x)) =
      exchangeFirstTwo ((1 : S) ⊗ₜ[R]
        (normalizeRightOverlap (R := R) (S := S) (A := A)) ((show K₂ from s ⊗ₜ[R] t) ⊗ₜ[S] x))
    rw [normalizeRightOverlap_tmul, exchangeFirstTwo_tmul]
    exact (triplePair₁₂_normalized_tmul (R := R) s t x).2

/-- Both last-pair inclusions place the pair scalar in the second free position. -/
theorem triplePair₂₃_normalized_inclusions :
    (normalizeTripleMiddle (R := R) (S := S) (A := A)).toRingEquiv.toRingHom.comp
        (triplePair₂₃_middleCoefficients (R := R) (S := S) (A := A)).toRingHom =
      insertInner.comp (normalizeLeftOverlap (R := R) (S := S) (A := A)).toRingEquiv.toRingHom ∧
    (normalizeTripleLast (R := R) (S := S) (A := A)).toRingEquiv.toRingHom.comp
        (triplePair₂₃_lastCoefficients (R := R) (S := S) (A := A)).toRingHom =
      insertInner.comp
        (normalizeRightOverlap (R := R) (S := S) (A := A)).toRingEquiv.toRingHom := by
  constructor
  · apply pairCoefficientRingHom_ext (RingEquiv.refl K)
    intro s t x
    change normalizeTripleMiddle ((triplePair₂₃_middleCoefficients (R := R) (S := S) (A := A))
        ((s ⊗ₜ[R] t) ⊗ₜ[S] x)) =
      (1 : S) ⊗ₜ[R] (normalizeLeftOverlap (R := R) (S := S) (A := A)) ((s ⊗ₜ[R] t) ⊗ₜ[S] x)
    rw [normalizeLeftOverlap_tmul]
    exact (triplePair₂₃_normalized_tmul (R := R) s t x).1
  · apply pairCoefficientRingHom_ext (show K ≃+* K₂ from RingEquiv.refl K)
    intro s t x
    change (normalizeTripleLast (R := R) (S := S) (A := A))
          ((triplePair₂₃_lastCoefficients (R := R) (S := S) (A := A))
            ((show K₂ from s ⊗ₜ[R] t) ⊗ₜ[S] x)) =
      (1 : S) ⊗ₜ[R] (normalizeRightOverlap (R := R) (S := S) (A := A))
          ((show K₂ from s ⊗ₜ[R] t) ⊗ₜ[S] x)
    rw [normalizeRightOverlap_tmul]
    exact (triplePair₂₃_normalized_tmul (R := R) s t x).2

/-- The outer-pair inclusions use the second and first free positions respectively. -/
theorem triplePair₁₃_normalized_inclusions :
    (normalizeTripleFirst (R := R) (S := S) (A := A)).toRingEquiv.toRingHom.comp
        (triplePair₁₃_firstCoefficients (R := R) (S := S) (A := A)).toRingHom =
      insertInner.comp (normalizeLeftOverlap (R := R) (S := S) (A := A)).toRingEquiv.toRingHom ∧
    (normalizeTripleLast (R := R) (S := S) (A := A)).toRingEquiv.toRingHom.comp
        (triplePair₁₃_lastCoefficients (R := R) (S := S) (A := A)).toRingHom =
      insertOuter.comp
        (normalizeRightOverlap (R := R) (S := S) (A := A)).toRingEquiv.toRingHom := by
  constructor
  · apply pairCoefficientRingHom_ext (RingEquiv.refl K)
    intro s t x
    change (normalizeTripleFirst (R := R) (S := S) (A := A))
      ((triplePair₁₃_firstCoefficients (R := R) (S := S) (A := A))
        ((s ⊗ₜ[R] t) ⊗ₜ[S] x)) =
      (1 : S) ⊗ₜ[R] (normalizeLeftOverlap (R := R) (S := S) (A := A)) ((s ⊗ₜ[R] t) ⊗ₜ[S] x)
    rw [normalizeLeftOverlap_tmul]
    exact (triplePair₁₃_normalized_tmul (R := R) s t x).1
  · apply pairCoefficientRingHom_ext (show K ≃+* K₂ from RingEquiv.refl K)
    intro s t x
    change (normalizeTripleLast (R := R) (S := S) (A := A))
          ((triplePair₁₃_lastCoefficients (R := R) (S := S) (A := A))
            ((show K₂ from s ⊗ₜ[R] t) ⊗ₜ[S] x)) =
      exchangeFirstTwo ((1 : S) ⊗ₜ[R]
        (normalizeRightOverlap (R := R) (S := S) (A := A)) ((show K₂ from s ⊗ₜ[R] t) ⊗ₜ[S] x))
    rw [normalizeRightOverlap_tmul, exchangeFirstTwo_tmul]
    exact (triplePair₁₃_normalized_tmul (R := R) s t x).2

end WP.AlgebraicGeometry.AffineDescent.AffineCech
