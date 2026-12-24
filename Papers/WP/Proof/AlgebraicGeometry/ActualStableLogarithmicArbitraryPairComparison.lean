import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitrarySections
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicFramedPairInverseAction

/-! The actual overlap agrees with marked section transport in its chosen frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

section PairComparison

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

local notation "Pair" => S ⊗[R] S
local notation "Pair₂" => RightOverlapScalarRing R S
local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "leftLeg" => pullback.fst u u
local notation "rightLeg" => pullback.snd u u
local notation "F₁" => cartesianStableFamily F (affineOverlapLeft R S)
local notation "F₂" => cartesianStableFamily F (affineOverlapRight R S)
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase
local instance : Algebra R (ringOf F) :=
  ((algebraMap S (ringOf F)).comp (algebraMap R S)).toAlgebra
local instance : IsScalarTower R S (ringOf F) := IsScalarTower.of_algebraMap_eq fun _ => rfl

variable (a : cartesianStableFamily F (pullback.fst (Spec.algebraMap R S) (Spec.algebraMap R S)) ≅
    cartesianStableFamily F (pullback.snd (Spec.algebraMap R S) (Spec.algebraMap R S)))

/-- Actual graded left-to-right transition in the chosen finite frames of the three curves. -/
abbrev pair := actualStableLogarithmicFramedPair F (C F) a (C F₁) (C F₂)

local notation "cmp" => ActualFramedPairComparison.map (pair F a)
local notation "b₁" => changeRing (S := Pair) F
local notation "b₂" => changeRing (S := Pair₂) F

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1500000 in
-- The inverse of the original marked arrow acts on sections in the forward direction.
/-- The comparison on the original pair is the tensor presentation of its section transport. -/
theorem onPair_comparison :
    (b₂).toRingEquiv.symm.toRingHom.comp
        ((forward (actualAffineStableCechTransition F a)).comp (b₁).toRingEquiv.toRingHom) =
      (cmp).toRingEquiv.toRingHom := by
  rw [← marked_map (actualAffineStableCechTransition F a)]
  exact actualStableLogarithmicFramedPair_inverseAction F (C F) a (C F₁) (C F₂)

end PairComparison

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

end
