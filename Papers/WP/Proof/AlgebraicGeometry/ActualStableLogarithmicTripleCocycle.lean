import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicTripleSquares

/-! The geometric triple cocycle induces the normalized section-algebra equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

section Algebraic

variable {R S A U V : Type} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

local notation "K" => S ⊗[R] S
local notation "K₂" => RightOverlapScalarRing R S
local notation "T₁" => S ⊗[R] (S ⊗[R] S)
local notation "T₂" => MiddleTripleScalarRing R S
local notation "T₃" => LastTripleScalarRing R S
local notation "Q" => S ⊗[R] (S ⊗[R] A)
local notation "swap" => exchangeFirstTwo (R := R) (S := S) (A := A)

/-- The normalized triple equation for the actual framed comparison. -/
def FramedCocycle
    [CommRing U] [CommRing V] [Algebra K U] [Algebra K V] [Algebra K₂ V]
    {G : ℕ → Submodule S A}
    {i : K ⊗[S] A ≃ₐ[K] U} {m : U ≃ₐ[K] V} {j : K₂ ⊗[S] A ≃ₐ[K₂] V}
    (E : ActualFramedPairComparison G i m j) : Prop :=
  ∀ q : Q,
      let θ := normalizedOverlapTransition E.map
      let L := Algebra.TensorProduct.map (AlgHom.id S S) θ.toAlgHom
      swap (L (swap (L q))) = L (swap q)

private abbrev overMiddle {D : Type} [CommRing D] [Algebra T₃ D] : Algebra T₂ D :=
  (inferInstance : Algebra T₃ D)

private theorem fromFrame
    [CommRing U] [CommRing V] [Algebra K U] [Algebra K V] [Algebra K₂ V]
    {G : ℕ → Submodule S A}
    {i : K ⊗[S] A ≃ₐ[K] U} {m : U ≃ₐ[K] V} {j : K₂ ⊗[S] A ≃ₐ[K₂] V}
    (E : ActualFramedPairComparison G i m j)
    (u : (T₁ ⊗[S] A) →+* (T₂ ⊗[S] A))
    (v : (T₂ ⊗[S] A) →+* (T₃ ⊗[S] A))
    (w : (T₁ ⊗[S] A) →+* (T₃ ⊗[S] A))
    (hc : v.comp u = w)
    (hu : u.comp (triplePair₁₂_firstCoefficients (R := R) (S := S) (A := A)).toRingHom =
      (triplePair₁₂_middleCoefficients (R := R) (S := S) (A := A)).toRingHom.comp
        E.map.toRingEquiv.toRingHom)
    (hv : v.comp (triplePair₂₃_middleCoefficients (R := R) (S := S) (A := A)).toRingHom =
      (triplePair₂₃_lastCoefficients (R := R) (S := S) (A := A)).toRingHom.comp
        E.map.toRingEquiv.toRingHom)
    (hw : w.comp (triplePair₁₃_firstCoefficients (R := R) (S := S) (A := A)).toRingHom =
      (triplePair₁₃_lastCoefficients (R := R) (S := S) (A := A)).toRingHom.comp
        E.map.toRingEquiv.toRingHom)
    {B D : Type} [CommRing B] [CommRing D] [Algebra T₂ B] [Algebra T₃ D]
    (x : T₂ ⊗[S] A ≃ₐ[T₂] B) (y : T₃ ⊗[S] A ≃ₐ[T₃] D)
    (e : let := overMiddle (R := R) (S := S) (D := D); B ≃ₐ[T₂] D)
    (hv' : let := overMiddle (R := R) (S := S) (D := D)
      v = y.toRingEquiv.symm.toRingHom.comp
      (e.toRingEquiv.toRingHom.comp x.toRingEquiv.toRingHom)) :
    FramedCocycle E := by
  have hs (t : T₁) : v (algebraMap T₂ (T₂ ⊗[S] A) (show T₂ from t)) =
      algebraMap T₃ (T₃ ⊗[S] A) (show T₃ from t) := by
    let := overMiddle (R := R) (S := S) (D := D)
    rw [hv']
    change y.symm (e (x (algebraMap T₂ (T₂ ⊗[S] A) (show T₂ from t)))) = _
    rw [x.commutes, e.commutes]
    exact y.symm.commutes (show T₃ from t)
  intro q
  exact normalizedTriple_of_actualPairRestrictions E.map E.commutes u v w hc hu hv hw hs q

end Algebraic

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "T₁" => S ⊗[R] (S ⊗[R] S)
local notation "T₂" => MiddleTripleScalarRing R S
local notation "T₃" => LastTripleScalarRing R S

local instance : Algebra R (ringOf F) :=
  ((algebraMap S (ringOf F)).comp (algebraMap R S)).toAlgebra
local instance : IsScalarTower R S (ringOf F) := IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (a : cartesianStableFamily F (pullback.fst (Spec.algebraMap R S) (Spec.algebraMap R S)) ≅
    cartesianStableFamily F (pullback.snd (Spec.algebraMap R S) (Spec.algebraMap R S)))


set_option maxRecDepth 7000 in
set_option maxHeartbeats 1600000 in
-- Compare the three actual tensor inclusions before contracting the free scalar factors.
/-- The original marked Čech cocycle gives the full algebra descent equation on the
chosen logarithmic section algebra, including all tensor scalars. -/
theorem pair_normalizedCocycle (h : StableMarkedCechCocycle u F a)
    : FramedCocycle (pair F a) := by
  have step₁ := fromFrame (pair F a)
  have step₂ := step₁ (tripleMap₁₂ F a) (tripleMap₂₃ F a) (tripleMap₁₃ F a)
  have step₃ := step₂ (tripleMap_comp F a h)
  have step₅ := step₃ (pairRestriction₁₂ F a) (pairRestriction₂₃ F a) (pairRestriction₁₃ F a)
    (changeRing (S := T₂) F) (changeRing (S := T₃) F)
    (marked (actualStableCechTripleScalarIso₂₃ F a)) (by
      unfold tripleMap₂₃
      rw [← marked_map])
  exact step₅

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
