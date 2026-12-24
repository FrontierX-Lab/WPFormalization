import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechNormalizedTransition

/-! The exact normalized form of a comparison extended from an actual
pair overlap to a triple overlap. -/

set_option autoImplicit false

open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A X Y Z : Type}
  [CommRing R] [CommRing S] [CommRing A]
  [CommRing X] [CommRing Y] [CommRing Z]
  [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

local notation "LeftRing" => (S ⊗[R] S) ⊗[S] A
local notation "RightRing" => RightOverlapScalarRing R S ⊗[S] A
local notation "PairRing" => S ⊗[R] A

/-- A commuting square on the actual pair rings turns into a pointwise
identity on their normalized coefficient coordinates. -/
theorem normalizedPairSquare_of_ringHom_commutes
    (e : LeftRing ≃ₐ[R] RightRing) (p : X ≃+* Z) (q : Y ≃+* Z)
    (i : LeftRing →+* X) (j : RightRing →+* Y) (m : X →+* Y)
    (h : m.comp i = j.comp e.toRingEquiv.toRingHom)
    (includeLeft includeRight : PairRing →+* Z)
    (hLeft : p.toRingHom.comp i =
      includeLeft.comp (normalizeLeftOverlap (R := R) (S := S) (A := A)).toRingEquiv.toRingHom)
    (hRight : q.toRingHom.comp j =
      includeRight.comp (normalizeRightOverlap (R := R) (S := S) (A := A)).toRingEquiv.toRingHom)
    (x : PairRing) :
    (q.toRingHom.comp (m.comp p.symm.toRingHom)) (includeLeft x) =
      includeRight (normalizedOverlapTransition e x) := by
  let n := normalizeLeftOverlap (R := R) (S := S) (A := A)
  let k := normalizeRightOverlap (R := R) (S := S) (A := A)
  let v := n.symm x
  have h₁ : p (i v) = includeLeft x := by
    have he := DFunLike.congr_fun hLeft v
    change p (i v) = includeLeft (n (n.symm x)) at he
    rw [AlgEquiv.apply_symm_apply] at he
    exact he
  have h₂ : m (i v) = j (e v) := DFunLike.congr_fun h v
  have h₃ : q (j (e v)) = includeRight (k (e v)) := DFunLike.congr_fun hRight (e v)
  change q (m (p.symm (includeLeft x))) = includeRight (k (e v))
  rw [← h₁, RingEquiv.symm_apply_apply, h₂, h₃]

end WP.AlgebraicGeometry.AffineDescent.AffineCech
