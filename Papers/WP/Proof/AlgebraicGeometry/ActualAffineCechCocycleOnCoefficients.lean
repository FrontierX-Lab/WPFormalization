import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechDiagonalNormalization

/-! In normalized overlap coordinates it suffices to verify the triple
equation on original section coefficients. -/

noncomputable section
set_option autoImplicit false

open Algebra.TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

private abbrev leftExtension (θ : S ⊗[R] A ≃ₐ[R] S ⊗[R] A) :=
  Algebra.TensorProduct.map (AlgHom.id S S) θ.toAlgHom

omit [IsScalarTower R S A] in
/-- The equations on the literal base scalars and original section
coefficients imply the full normalized triple equation. -/
theorem normalizedTriple_of_coefficients (θ : S ⊗[R] A ≃ₐ[R] S ⊗[R] A)
    (source : ∀ s : S, θ (s ⊗ₜ[R] (1 : A)) = (1 : S) ⊗ₜ[R] algebraMap S A s)
    (target : ∀ s : S, θ ((1 : S) ⊗ₜ[R] algebraMap S A s) = s ⊗ₜ[R] (1 : A))
    (coefficients : ∀ a : A, let L := leftExtension θ
      let z := (1 : S) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] a)
      exchangeFirstTwo (L (exchangeFirstTwo (L z))) = L (exchangeFirstTwo z))
    (z : S ⊗[R] (S ⊗[R] A)) :
    let L := leftExtension θ
    exchangeFirstTwo (L (exchangeFirstTwo (L z))) = L (exchangeFirstTwo z) := by
  let L := (leftExtension θ).restrictScalars R
  let T := (exchangeFirstTwo (R := R) (S := S) (A := A)).toAlgHom
  have hL (s : S) (x : S ⊗[R] A) : L (s ⊗ₜ[R] x) = s ⊗ₜ[R] θ x := rfl
  have hT (s t : S) (a : A) : T (s ⊗ₜ[R] (t ⊗ₜ[R] a)) = t ⊗ₜ[R] (s ⊗ₜ[R] a) :=
    exchangeFirstTwo_tmul s t a
  have h1 : θ ((1 : S) ⊗ₜ[R] (1 : A)) = (1 : S) ⊗ₜ[R] (1 : A) := map_one θ
  let f := T.comp (L.comp (T.comp L))
  let g := L.comp T
  have hfg : f = g := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro s
      change T (L (T (L (s ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : A)))))) =
        L (T (s ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : A))))
      simp only [hL, hT, h1, source]
    · apply Algebra.TensorProduct.ext
      · apply AlgHom.ext
        intro s
        change T (L (T (L ((1 : S) ⊗ₜ[R] (s ⊗ₜ[R] (1 : A)))))) =
          L (T ((1 : S) ⊗ₜ[R] (s ⊗ₜ[R] (1 : A))))
        simp only [hL, hT, h1, source, target]
      · apply AlgHom.ext
        intro a
        exact coefficients a
  exact AlgHom.congr_fun hfg z

local notation "K" => S ⊗[R] S
local notation "K₂" => RightOverlapScalarRing R S

/-- Recover the normalized affine datum using the original scalar maps,
the true diagonal comparison and the triple equation on section coefficients. -/
def normalizedOverlapDatum_of_coefficients
    (e : (K ⊗[S] A) ≃ₐ[R] (K₂ ⊗[S] A))
    (he : ∀ x : K, e (algebraMap K (K ⊗[S] A) x) =
      algebraMap K₂ (K₂ ⊗[S] A) (show K₂ from x))
    (diagonal : ∀ y, rightOverlapSectionDiagonal (e y) =
      leftOverlapSectionDiagonal (R := R) (S := S) (A := A) y)
    (coefficients : ∀ a : A, let L := leftExtension (normalizedOverlapTransition e)
      let z := (1 : S) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] a)
      exchangeFirstTwo (L (exchangeFirstTwo (L z))) = L (exchangeFirstTwo z)) :
    Datum (R := R) (S := S) (A := A) where
  transition := normalizedOverlapTransition e
  sourceScalar := normalizedOverlapTransition_sourceScalar e he
  targetScalar := normalizedOverlapTransition_targetScalar e he
  diagonal := normalizedOverlapTransition_diagonal e diagonal
  triple := normalizedTriple_of_coefficients (normalizedOverlapTransition e)
    (normalizedOverlapTransition_sourceScalar e he)
    (normalizedOverlapTransition_targetScalar e he) coefficients

end WP.AlgebraicGeometry.AffineDescent.AffineCech
