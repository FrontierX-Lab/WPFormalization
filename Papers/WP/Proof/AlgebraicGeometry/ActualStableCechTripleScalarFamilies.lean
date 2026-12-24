import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechTripleGrounds
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineStableCechTripleFamily

/-! The actual marked triple cocycle written on the original three affine
scalar extensions of the stable marked family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

local notation "T₁" => S ⊗[R] (S ⊗[R] S)
local notation "T₂" => MiddleTripleScalarRing R S
local notation "T₃" => LastTripleScalarRing R S

private abbrev cover := Spec.map (CommRingCat.ofHom (algebraMap R S))
private abbrev left := pullback.fst (cover (R := R) (S := S)) (cover (R := R) (S := S))
private abbrev right := pullback.snd (cover (R := R) (S := S)) (cover (R := R) (S := S))

private abbrev f₁ := Spec.map (CommRingCat.ofHom (algebraMap S T₁))
private abbrev f₂ := Spec.map (CommRingCat.ofHom (algebraMap S T₂))
private abbrev f₃ := Spec.map (CommRingCat.ofHom (algebraMap S T₃))

variable (a : cartesianStableFamily F (left (R := R) (S := S)) ≅
    cartesianStableFamily F (right (R := R) (S := S)))

/-- The actual marked isomorphism on the first pair of original affine scalar extensions. -/
def actualStableCechTripleScalarIso₁₂ :
    cartesianStableFamily F (f₁ (R := R) (S := S)) ≅
      cartesianStableFamily F (f₂ (R := R) (S := S)) :=
  actualAffineStableCechRestriction F a (affineTriplePair₁₂ R S) _ _
    (affineTriple_first_scalarMap R S) (affineTriple_middle_scalarMap R S)

/-- The actual marked isomorphism on the last pair of original affine scalar extensions. -/
def actualStableCechTripleScalarIso₂₃ :
    cartesianStableFamily F (f₂ (R := R) (S := S)) ≅
      cartesianStableFamily F (f₃ (R := R) (S := S)) :=
  actualAffineStableCechRestriction F a (affineTriplePair₂₃ R S) _ _
    ((affineTriple_middleLeg R S).symm.trans (affineTriple_middle_scalarMap R S))
    (affineTriple_last_scalarMap R S)

/-- The actual marked isomorphism on the first and last original affine scalar extensions. -/
def actualStableCechTripleScalarIso₁₃ :
    cartesianStableFamily F (f₁ (R := R) (S := S)) ≅
      cartesianStableFamily F (f₃ (R := R) (S := S)) :=
  actualAffineStableCechRestriction F a (affineTriplePair₁₃ R S) _ _
    ((affineTriple_firstLeg R S).symm.trans (affineTriple_first_scalarMap R S))
    ((affineTriple_lastLeg R S).symm.trans (affineTriple_last_scalarMap R S))

/-- The actual marked cocycle holds on the literal three scalar extensions. -/
theorem actualStableCechTripleScalarIso_comp
    (h : StableMarkedCechCocycle (cover (R := R) (S := S)) F a) :
    actualStableCechTripleScalarIso₁₂ F a ≪≫ actualStableCechTripleScalarIso₂₃ F a =
      actualStableCechTripleScalarIso₁₃ F a :=
  actualAffineStableCechRestriction_triple_of_legs F a h (affineTriple_first_scalarMap R S)
    (affineTriple_middle_scalarMap R S) (affineTriple_last_scalarMap R S)

end WP.AlgebraicGeometry.MarkedCurves
