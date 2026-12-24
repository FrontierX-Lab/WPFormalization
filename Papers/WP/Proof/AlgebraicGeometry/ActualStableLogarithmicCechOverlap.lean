import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechNormalizedTransition
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechSchemeOverlap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicSectionRingBaseChange

/-! An exact isomorphism on the original stable marked affine overlap
induces the actual section-ring transition in Čech coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
  [IsLocallyNoetherian (Spec (CommRingCat.of S))]
  [IsLocallyNoetherian (Spec (CommRingCat.of (S ⊗[R] S)))]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

local notation "D₀" => S ⊗[R] S
local notation "K₂" => RightOverlapScalarRing R S
local notation "A" => actualStableLogarithmicFiniteFrameSectionAlgebra F

local instance : Algebra R A := ((algebraMap S A).comp (algebraMap R S)).toAlgebra
local instance : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq fun _ => rfl

private abbrev F₁ := cartesianStableFamily F (affineOverlapLeft R S)
private abbrev F₂ := cartesianStableFamily F (affineOverlapRight R S)

local instance : IsLocallyNoetherian (Spec (CommRingCat.of K₂)) :=
  inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of D₀)))

private abbrev b₁ := actualStableLogarithmicFiniteFrameSectionAlgebra_baseChange (K := D₀) F
private abbrev b₂ := actualStableLogarithmicFiniteFrameSectionAlgebra_baseChange (K := K₂) F

variable (a : MarkedFamilyIso (F₂ (R := R) F).prestable.projection
    (F₁ (R := R) F).prestable.projection
    (F₂ (R := R) F).prestable.marks (F₁ (R := R) F).prestable.marks)

private abbrev middle := actualStableLogarithmicFiniteFrameSectionAlgebra_familyIso (R := D₀)
  (F := F₁ (R := R) F) (H := F₂ (R := R) F) a

private instance rightPairGround : Algebra D₀ (K₂ ⊗[S] A) :=
  inferInstanceAs (Algebra K₂ (K₂ ⊗[S] A))

private instance : IsScalarTower R D₀ (K₂ ⊗[S] A) :=
  inferInstanceAs (IsScalarTower R K₂ (K₂ ⊗[S] A))

private def rebaseAlgEquiv {U V P Q : Type} [CommRing U] [CommRing V]
    [CommRing P] [CommRing Q] [Algebra U P] [Algebra U Q] [Algebra V P] [Algebra V Q]
    (i : U →+* V) (e : P ≃ₐ[V] Q)
    (hP : ∀ u, algebraMap U P u = algebraMap V P (i u))
    (hQ : ∀ u, algebraMap U Q u = algebraMap V Q (i u)) : P ≃ₐ[U] Q where
  __ := e.toRingEquiv
  commutes' u :=
    (congrArg e (hP u)).trans ((e.commutes (i u)).trans (hQ u).symm)

private abbrev H₁ := actualStableLogarithmicFiniteFrameSectionAlgebra (F₁ (R := R) F)
private abbrev H₂ := actualStableLogarithmicFiniteFrameSectionAlgebra (F₂ (R := R) F)

private def rightPairTag : D₀ →+* K₂ := RingHom.id D₀

private def rightBaseChangeOverPair : (K₂ ⊗[S] A) ≃ₐ[D₀] H₂ (R := R) F := by
  let e : (K₂ ⊗[S] A) ≃ₐ[K₂] H₂ (R := R) F := b₂ (R := R) F
  exact rebaseAlgEquiv (rightPairTag (R := R) (S := S)) e (fun _ => rfl) (fun _ => rfl)


private def overlapComparisonOverPair : (D₀ ⊗[S] A) ≃ₐ[D₀] (K₂ ⊗[S] A) := by
  let e₁ : (D₀ ⊗[S] A) ≃ₐ[D₀] H₁ (R := R) F := b₁ (R := R) F
  let e₂ : (K₂ ⊗[S] A) ≃ₐ[D₀] H₂ (R := R) F := rightBaseChangeOverPair F
  let m : H₁ (R := R) F ≃ₐ[D₀] H₂ (R := R) F := middle (R := R) F a
  exact e₁.trans (m.trans e₂.symm)


private def overlapComparisonGround : (D₀ ⊗[S] A) ≃ₐ[R] (K₂ ⊗[S] A) :=
  (overlapComparisonOverPair F a).restrictScalars R

private theorem overlapComparison_commutes (k : D₀) :
    overlapComparisonGround F a (algebraMap D₀ (D₀ ⊗[S] A) k) =
      algebraMap K₂ (K₂ ⊗[S] A) (show K₂ from k) :=
  (overlapComparisonOverPair F a).commutes k

/-- The normalized comparison is induced by the actual double-base stable
family isomorphism and the two genuine scalar extension maps. -/
def actualStableLogarithmicSectionCechOverlapTransition :
    (S ⊗[R] A) ≃ₐ[R] (S ⊗[R] A) :=
  normalizedOverlapTransition (overlapComparisonGround F a)

/-- The original scalar from the first marked-family leg is transported to the other leg. -/
theorem actualStableLogarithmicSectionCechOverlapTransition_sourceScalar (s : S) :
    actualStableLogarithmicSectionCechOverlapTransition F a (s ⊗ₜ[R] (1 : A)) =
      (1 : S) ⊗ₜ[R] algebraMap S A s :=
  normalizedOverlapTransition_sourceScalar (overlapComparisonGround F a)
    (overlapComparison_commutes F a) s

/-- The original scalar from the second marked-family leg is transported to the first leg. -/
theorem actualStableLogarithmicSectionCechOverlapTransition_targetScalar (s : S) :
    actualStableLogarithmicSectionCechOverlapTransition F a ((1 : S) ⊗ₜ[R] algebraMap S A s) =
      s ⊗ₜ[R] (1 : A) :=
  normalizedOverlapTransition_targetScalar (overlapComparisonGround F a)
    (overlapComparison_commutes F a) s

/-- The exact pair algebra comparison before the two Čech coordinate
normalizations. -/
abbrev actualStableLogarithmicSectionCechOverlapPairComparison :
    (D₀ ⊗[S] A) ≃ₐ[R] (K₂ ⊗[S] A) :=
  overlapComparisonGround F a

/-- The double-base comparison preserves the literal structural scalars
on the original overlap's common affine ring. -/
theorem actualStableLogarithmicSectionCechOverlapPairComparison_commutes (k : D₀) :
    actualStableLogarithmicSectionCechOverlapPairComparison F a
        (algebraMap D₀ (D₀ ⊗[S] A) k) =
      algebraMap K₂ (K₂ ⊗[S] A) (show K₂ from k) :=
  overlapComparison_commutes F a k

end WP.AlgebraicGeometry.MarkedCurves
