import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicChangeRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitraryPairSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitraryTripleMaps
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechTripleFromPairs

/-! The three coefficient squares and structural scalars for the marked triple cocycle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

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

local notation "cmp" => ActualFramedPairComparison.map (pair F a)

/-- Tensor extension and the marked transition agree on this edge of the triple overlap. -/
theorem pairRestriction₁₂ :
    (tripleMap₁₂ F a).comp
        (triplePair₁₂_firstCoefficients (R := R) (S := S) (A := ringOf F)).toRingHom =
      (triplePair₁₂_middleCoefficients (R := R) (S := S) (A := ringOf F)).toRingHom.comp
        (cmp).toRingEquiv.toRingHom := by
  have hi := restriction_changeRing F (affineTriplePair₁₂_firstGround (R := R) (S := S))
    (affineTriplePair₁₂ R S) affineTriplePair₁₂_firstGround_specMap
    (affineTriple_first_scalarMap R S)
  have hj := restriction_changeRing F (affineTriplePair₁₂_middleGround (R := R) (S := S))
    (affineTriplePair₁₂ R S) affineTriplePair₁₂_middleGround_specMap
    (affineTriple_middle_scalarMap R S)
  have result := onPair_square F a (affineTriplePair₁₂ R S) _ _
    (affineTriple_first_scalarMap R S)
    (affineTriple_middle_scalarMap R S)
    (changeRing (S := T₁) F).toRingEquiv (changeRing (S := T₂) F).toRingEquiv
    (triplePair₁₂_firstCoefficients (R := R) (S := S) (A := ringOf F)).toRingHom
    (triplePair₁₂_middleCoefficients (R := R) (S := S) (A := ringOf F)).toRingHom hi hj
  exact result

/-- Tensor extension and the marked transition agree on this edge of the triple overlap. -/
theorem pairRestriction₂₃ :
    (tripleMap₂₃ F a).comp
        (triplePair₂₃_middleCoefficients (R := R) (S := S) (A := ringOf F)).toRingHom =
      (triplePair₂₃_lastCoefficients (R := R) (S := S) (A := ringOf F)).toRingHom.comp
        (cmp).toRingEquiv.toRingHom := by
  have hi := restriction_changeRing F (affineTriplePair₂₃_middleGround (R := R) (S := S))
    (affineTriplePair₂₃ R S) affineTriplePair₂₃_middleGround_specMap
    ((affineTriple_middleLeg R S).symm.trans (affineTriple_middle_scalarMap R S))
  have hj := restriction_changeRing F (affineTriplePair₂₃_lastGround (R := R) (S := S))
    (affineTriplePair₂₃ R S) affineTriplePair₂₃_lastGround_specMap
    (affineTriple_last_scalarMap R S)
  have result := onPair_square F a (affineTriplePair₂₃ R S) _ _
    ((affineTriple_middleLeg R S).symm.trans (affineTriple_middle_scalarMap R S))
    (affineTriple_last_scalarMap R S)
    (changeRing (S := T₂) F).toRingEquiv (changeRing (S := T₃) F).toRingEquiv
    (triplePair₂₃_middleCoefficients (R := R) (S := S) (A := ringOf F)).toRingHom
    (triplePair₂₃_lastCoefficients (R := R) (S := S) (A := ringOf F)).toRingHom hi hj
  exact result

/-- Tensor extension and the marked transition agree on this edge of the triple overlap. -/
theorem pairRestriction₁₃ :
    (tripleMap₁₃ F a).comp
        (triplePair₁₃_firstCoefficients (R := R) (S := S) (A := ringOf F)).toRingHom =
      (triplePair₁₃_lastCoefficients (R := R) (S := S) (A := ringOf F)).toRingHom.comp
        (cmp).toRingEquiv.toRingHom := by
  have hi := restriction_changeRing F (affineTriplePair₁₃_firstGround (R := R) (S := S))
    (affineTriplePair₁₃ R S) affineTriplePair₁₃_firstGround_specMap
    ((affineTriple_firstLeg R S).symm.trans (affineTriple_first_scalarMap R S))
  have hj := restriction_changeRing F (affineTriplePair₁₃_lastGround (R := R) (S := S))
    (affineTriplePair₁₃ R S) affineTriplePair₁₃_lastGround_specMap
    ((affineTriple_lastLeg R S).symm.trans (affineTriple_last_scalarMap R S))
  have result := onPair_square F a (affineTriplePair₁₃ R S) _ _
    ((affineTriple_firstLeg R S).symm.trans (affineTriple_first_scalarMap R S))
    ((affineTriple_lastLeg R S).symm.trans (affineTriple_last_scalarMap R S))
    (changeRing (S := T₁) F).toRingEquiv (changeRing (S := T₃) F).toRingEquiv
    (triplePair₁₃_firstCoefficients (R := R) (S := S) (A := ringOf F)).toRingHom
    (triplePair₁₃_lastCoefficients (R := R) (S := S) (A := ringOf F)).toRingHom hi hj
  exact result

private theorem scalarTransport
    {K A B C D : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (x : A ≃ₐ[K] B) (y : C ≃ₐ[K] D) (e : B ≃ₐ[K] D) (t : K) :
    (y.toRingEquiv.symm.toRingHom.comp
      (e.toRingEquiv.toRingHom.comp x.toRingEquiv.toRingHom)) (algebraMap K A t) =
        algebraMap K C t := by
  change y.symm (e (x (algebraMap K A t))) = _
  rw [x.commutes, e.commutes, y.symm.commutes]

/-- The middle-to-last comparison preserves the original triple scalars. -/
theorem middleScalar (t : T₁) :
    tripleMap₂₃ F a (algebraMap T₂ (T₂ ⊗[S] ringOf F) (show T₂ from t)) =
      algebraMap T₃ (T₃ ⊗[S] ringOf F) (show T₃ from t) := by
  unfold tripleMap₂₃
  rw [← marked_map]
  let : Algebra T₂ (T₃ ⊗[S] ringOf F) := inferInstanceAs (Algebra T₃ (T₃ ⊗[S] ringOf F))
  have result := scalarTransport (K := T₂)
    (A := T₂ ⊗[S] ringOf F) (C := T₃ ⊗[S] ringOf F)
    (changeRing (S := T₂) F) (changeRing (S := T₃) F)
    (marked (actualStableCechTripleScalarIso₂₃ F a))
  rw [result]
  rfl


end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
