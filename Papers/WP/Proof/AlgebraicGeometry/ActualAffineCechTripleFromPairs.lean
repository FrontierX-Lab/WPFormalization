import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechNormalizedPairSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechTriplePairInclusions
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechTripleNormalizedCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechCocycleOnCoefficients

/-! The three actual restrictions to pairs yield the full Čech cocycle.
Only the middle-to-last map needs to carry an extra scalar past the pair comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

local notation "P" => S ⊗[R] A
local notation "Q" => S ⊗[R] P
local notation "swap" => exchangeFirstTwo (R := R) (S := S) (A := A)

omit [IsScalarTower R S A] in
private theorem normalizedTriple_of_pairInclusions
    (θ : P ≃ₐ[R] P)
    (source : ∀ s : S, θ (s ⊗ₜ[R] (1 : A)) = (1 : S) ⊗ₜ[R] algebraMap S A s)
    (target : ∀ s : S, θ ((1 : S) ⊗ₜ[R] algebraMap S A s) = s ⊗ₜ[R] (1 : A))
    (x y z : Q →+* Q) (hc : y.comp x = z)
    (hx : ∀ a : P, x (swap ((1 : S) ⊗ₜ[R] a)) = swap ((1 : S) ⊗ₜ[R] θ a))
    (hy : ∀ a : P, y ((1 : S) ⊗ₜ[R] a) = (1 : S) ⊗ₜ[R] θ a)
    (hz : ∀ a : P, z ((1 : S) ⊗ₜ[R] a) = swap ((1 : S) ⊗ₜ[R] θ a))
    (hs : ∀ s : S, y (s ⊗ₜ[R] (1 : P)) = s ⊗ₜ[R] (1 : P))
    (w : Q) :
    let L := Algebra.TensorProduct.map (AlgHom.id S S) θ.toAlgHom
    swap (L (swap (L w))) = L (swap w) := by
  let L := Algebra.TensorProduct.map (AlgHom.id S S) θ.toAlgHom
  have hL (s : S) (a : P) : L (s ⊗ₜ[R] a) = s ⊗ₜ[R] θ a := rfl
  have hy' (t : Q) : y t = L t := by
    induction t using TensorProduct.inductionOn with
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul s a =>
      have e : s ⊗ₜ[R] a = (s ⊗ₜ[R] (1 : P)) * ((1 : S) ⊗ₜ[R] a) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hL, e, map_mul, hs, hy, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  refine normalizedTriple_of_coefficients θ source target ?_ w
  intro a
  let t : P := (1 : S) ⊗ₜ[R] a
  let v : Q := (1 : S) ⊗ₜ[R] t
  have hv : swap v = v := exchangeFirstTwo_tmul 1 1 a
  have h : y (x (swap v)) = z (swap v) := DFunLike.congr_fun hc _
  have hx' : x (swap v) = swap (L v) := hx t
  have hz' : z v = swap (L v) := hz t
  rw [hx', hy', hv, hz'] at h
  have h' := congrArg (swap) h
  rw [exchangeFirstTwo_involutive] at h'
  change swap (L (swap (L v))) = L (swap v)
  rw [hv]
  exact h'

local notation "K" => S ⊗[R] S
local notation "K₂" => RightOverlapScalarRing R S
local notation "T₁" => S ⊗[R] (S ⊗[R] S)
local notation "T₂" => MiddleTripleScalarRing R S
local notation "T₃" => LastTripleScalarRing R S
local notation "E₁" => AlgEquiv.toRingEquiv (normalizeTripleFirst (R := R) (S := S) (A := A))
local notation "E₂" => AlgEquiv.toRingEquiv (normalizeTripleMiddle (R := R) (S := S) (A := A))
local notation "E₃" => AlgEquiv.toRingEquiv (normalizeTripleLast (R := R) (S := S) (A := A))

private abbrev inner : P →+* Q :=
  (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := P)).toRingHom
private abbrev outer : P →+* Q :=
  (swap).toRingHom.comp (inner (R := R) (S := S) (A := A))

private theorem middleScalar_normalized
    (v : (T₂ ⊗[S] A) →+* (T₃ ⊗[S] A))
    (hv : ∀ t : T₁, v (algebraMap T₂ (T₂ ⊗[S] A) (show T₂ from t)) =
      algebraMap T₃ (T₃ ⊗[S] A) (show T₃ from t)) (s : S) :
    ((E₃).toRingHom.comp (v.comp (E₂).symm.toRingHom)) (s ⊗ₜ[R] (1 : P)) =
      s ⊗ₜ[R] (1 : P) := by
  let t : T₁ := s ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : S))
  let u := algebraMap T₂ (T₂ ⊗[S] A) (show T₂ from t)
  have hu : E₂ u = s ⊗ₜ[R] (1 : P) := by
    change normalizeTripleMiddle (R := R) (S := S) (A := A)
      ((show T₂ from t) ⊗ₜ[S] (1 : A)) = s ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : A))
    exact (normalizeTripleMiddle_tmul (R := R) s 1 1 (1 : A)).trans (by rw [one_smul])
  have hw : E₃ (v u) = s ⊗ₜ[R] (1 : P) := by
    unfold u
    rw [hv t]
    change normalizeTripleLast (R := R) (S := S) (A := A)
      ((show T₃ from t) ⊗ₜ[S] (1 : A)) = s ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (1 : A))
    exact (normalizeTripleLast_tmul (R := R) s 1 1 (1 : A)).trans (by rw [one_smul])
  change E₃ (v ((E₂).symm (s ⊗ₜ[R] (1 : P)))) = _
  rw [(E₂).symm_apply_eq.mpr hu.symm]
  exact hw

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1100000 in
-- The three scalar extensions use the three different embeddings of S into the triple.
/-- The full algebra descent equation follows from the commuting pair inclusions,
the triple composition, and preservation of the middle map's structural scalars. -/
theorem normalizedTriple_of_actualPairRestrictions
    (e : (K ⊗[S] A) ≃ₐ[R] (K₂ ⊗[S] A))
    (he : ∀ t : K, e (algebraMap K (K ⊗[S] A) t) =
      algebraMap K₂ (K₂ ⊗[S] A) (show K₂ from t))
    (u : (T₁ ⊗[S] A) →+* (T₂ ⊗[S] A))
    (v : (T₂ ⊗[S] A) →+* (T₃ ⊗[S] A))
    (w : (T₁ ⊗[S] A) →+* (T₃ ⊗[S] A))
    (hc : v.comp u = w)
    (hu : u.comp (triplePair₁₂_firstCoefficients (R := R) (S := S) (A := A)).toRingHom =
      (triplePair₁₂_middleCoefficients (R := R) (S := S) (A := A)).toRingHom.comp
        e.toRingEquiv.toRingHom)
    (hv : v.comp (triplePair₂₃_middleCoefficients (R := R) (S := S) (A := A)).toRingHom =
      (triplePair₂₃_lastCoefficients (R := R) (S := S) (A := A)).toRingHom.comp
        e.toRingEquiv.toRingHom)
    (hw : w.comp (triplePair₁₃_firstCoefficients (R := R) (S := S) (A := A)).toRingHom =
      (triplePair₁₃_lastCoefficients (R := R) (S := S) (A := A)).toRingHom.comp
        e.toRingEquiv.toRingHom)
    (hs : ∀ t : T₁, v (algebraMap T₂ (T₂ ⊗[S] A) (show T₂ from t)) =
      algebraMap T₃ (T₃ ⊗[S] A) (show T₃ from t)) (q : Q) :
    let L := Algebra.TensorProduct.map (AlgHom.id S S) (normalizedOverlapTransition e).toAlgHom
    swap (L (swap (L q))) = L (swap q) := by
  let x := (E₂).toRingHom.comp (u.comp (E₁).symm.toRingHom)
  let y := (E₃).toRingHom.comp (v.comp (E₂).symm.toRingHom)
  let z := (E₃).toRingHom.comp (w.comp (E₁).symm.toRingHom)
  have h : y.comp x = z := by
    apply RingHom.ext
    intro a
    change E₃ (v ((E₂).symm (E₂ (u ((E₁).symm a))))) = E₃ (w ((E₁).symm a))
    rw [RingEquiv.symm_apply_apply]
    exact congrArg (E₃) (DFunLike.congr_fun hc _)
  have h₁ := triplePair₁₂_normalized_inclusions (R := R) (S := S) (A := A)
  have h₂ := triplePair₂₃_normalized_inclusions (R := R) (S := S) (A := A)
  have h₃ := triplePair₁₃_normalized_inclusions (R := R) (S := S) (A := A)
  let i := inner (R := R) (S := S) (A := A)
  let j := outer (R := R) (S := S) (A := A)
  exact normalizedTriple_of_pairInclusions (normalizedOverlapTransition e)
    (normalizedOverlapTransition_sourceScalar e he) (normalizedOverlapTransition_targetScalar e he)
    x y z h
    (normalizedPairSquare_of_ringHom_commutes e E₁ E₂ _ _ u hu j j h₁.1 h₁.2)
    (normalizedPairSquare_of_ringHom_commutes e E₂ E₃ _ _ v hv i i h₂.1 h₂.2)
    (normalizedPairSquare_of_ringHom_commutes e E₁ E₃ _ _ w hw i j h₃.1 h₃.2)
    (middleScalar_normalized v hs) q

end WP.AlgebraicGeometry.AffineDescent.AffineCech
