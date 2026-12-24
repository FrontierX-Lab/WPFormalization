import Papers.WP.Proof.AlgebraicGeometry.ActualAffineStableCechTransition
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicSectionRingFamilyIsoComposition

/-! Direct and iterated descriptions of an actual stable marked pair
restriction induce the same original logarithmic section maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

section Forward

variable {K : Type} [CommRing K] [IsLocallyNoetherian (Spec (CommRingCat.of K))]
    {g n : ℕ} {F H J : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n}

/-- A comparison of the original marked families transports the original
logarithmic sections in the forward direction using the inverse map. -/
abbrev actualStableLogarithmicFiniteFrameSectionAlgebra_forwardComparison (a : F ≅ H) :=
  actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback (R := K) (F := F) (H := H) a.inv

/-- The forward logarithmic comparison respects original marked composition. -/
theorem actualStableLogarithmicFiniteFrameSectionAlgebra_forwardComparison_comp
    (a : F ≅ H) (b : H ≅ J) :
    (actualStableLogarithmicFiniteFrameSectionAlgebra_forwardComparison b).comp
      (actualStableLogarithmicFiniteFrameSectionAlgebra_forwardComparison a) =
      actualStableLogarithmicFiniteFrameSectionAlgebra_forwardComparison (a ≪≫ b) :=
  actualStableLogarithmicFiniteFrameSectionAlgebra_familyPullback_comp
    (R := K) (F := F) (H := H) (J := J) a.inv b.inv

end Forward

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
  [IsLocallyNoetherian (Spec (CommRingCat.of T))] {g n : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

private abbrev cover := Spec.map (CommRingCat.ofHom (algebraMap R S))
private abbrev firstLeg := pullback.fst (cover (R := R) (S := S)) (cover (R := R) (S := S))
private abbrev secondLeg := pullback.snd (cover (R := R) (S := S)) (cover (R := R) (S := S))

variable (a : cartesianStableFamily F (firstLeg (R := R) (S := S)) ≅
    cartesianStableFamily F (secondLeg (R := R) (S := S)))
  (w : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (S ⊗[R] S)))
  (p q : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of S))
  (hp : w ≫ affineOverlapLeft R S = p) (hq : w ≫ affineOverlapRight R S = q)

private abbrev toIteratedLeft :=
  cartesianStableFamilyDirectToIterated F (affineOverlapLeft R S) w p hp
private abbrev toIteratedRight :=
  cartesianStableFamilyDirectToIterated F (affineOverlapRight R S) w q hq

local notation "forward" => actualStableLogarithmicFiniteFrameSectionAlgebra_forwardComparison

set_option maxHeartbeats 350000 in
-- Elaboration compares the actual frames of the two pairs of Cartesian families.
/-- The actual marked pair restriction commutes with the two original
ring comparisons between a direct and an iterated Cartesian family. -/
theorem actualStableLogarithmicCechRestriction_forwardComparison :
    (forward ((cartesianStableFamilyFunctor w).mapIso
        (actualAffineStableCechTransition F a))).comp
        (forward (toIteratedLeft F w p hp)) =
      (forward (toIteratedRight F w q hq)).comp
        (forward (actualAffineStableCechRestriction F a w p q hp hq)) := by
  let b := toIteratedLeft F w p hp
  let c := toIteratedRight F w q hq
  let e := (cartesianStableFamilyFunctor w).mapIso (actualAffineStableCechTransition F a)
  let d := actualAffineStableCechRestriction F a w p q hp hq
  have h : d ≪≫ c = b ≪≫ e := actualAffineStableCechRestriction_cartesian_comp F a w p q hp hq
  exact (actualStableLogarithmicFiniteFrameSectionAlgebra_forwardComparison_comp b e).trans
    ((congrArg (fun k => forward k) h.symm).trans
      (actualStableLogarithmicFiniteFrameSectionAlgebra_forwardComparison_comp d c).symm)

end WP.AlgebraicGeometry.MarkedCurves
