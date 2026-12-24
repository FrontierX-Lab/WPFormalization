import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeRelativeAdjunctionOverlap

/-! The canonical comparison of literal relative node adjunction lines
satisfies the cocycle on the actual common affine triple overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

open Algebra TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable (R C D B : Type) [CommRing R] [CommRing C] [CommRing D] [CommRing B]
    [Algebra R C] [Algebra R D] [Algebra C B] [Algebra D B] [Algebra R B]
    [IsScalarTower R C B] [IsScalarTower R D B] [Algebra.FormallyEtale R C] [Algebra.FormallyEtale R D]

private abbrev A (S : Type) [CommRing S] (a : S) := NodeTensor.CoordinateRing S a
private abbrev E (S : Type) [CommRing S] (a : S) := actualUniversalNodeNativeAdjunction S a
local instance etaleNodeCocycleRing (S : Type) [CommRing S] (a : S) : CommRing (A S a) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing S a))

variable (a : C) (b : D) [Algebra (A C a) B] [Algebra (A D b) B]
  [IsScalarTower C (A C a) B] [IsScalarTower D (A D b) B] [Algebra.Etale (A C a) B] [Algebra.Etale (A D b) B]

/-- The unique comparison determined by the two actual relative fundamental maps. -/
def actualEtaleNodeGroundAdjunctionComparison :
    letI := actualUniversalNodeNativeAdjunctionModule C a
    letI := actualUniversalNodeNativeAdjunctionModule D b
    B ⊗[A C a] E C a ≃ₗ[B] B ⊗[A D b] E D b := by
  letI := actualUniversalNodeNativeAdjunctionModule C a
  letI := actualUniversalNodeNativeAdjunctionModule D b
  exact (existsUnique_actualEtaleNodeGroundAdjunctionComparison R C B a D b).choose

/-- The canonical comparison composes with the exact fundamental map. -/
theorem actualEtaleNodeGroundAdjunctionComparison_fundamental :
    letI := actualUniversalNodeNativeAdjunctionModule C a
    letI := actualUniversalNodeNativeAdjunctionModule D b
    (actualEtaleNodeGroundAdjunctionComparison R C D B a b).toLinearMap.comp
      (actualEtaleNodeGroundFundamentalDifferential R C B a) =
        actualEtaleNodeGroundFundamentalDifferential R D B b :=
  (existsUnique_actualEtaleNodeGroundAdjunctionComparison R C B a D b).choose_spec.1

/-- Agreement on the original fundamental map determines the comparison on the actual overlap. -/
theorem actualEtaleNodeGroundAdjunctionComparison_eq :
    letI := actualUniversalNodeNativeAdjunctionModule C a
    letI := actualUniversalNodeNativeAdjunctionModule D b
    ∀ (e : B ⊗[A C a] E C a ≃ₗ[B] B ⊗[A D b] E D b),
      e.toLinearMap.comp (actualEtaleNodeGroundFundamentalDifferential R C B a) =
        actualEtaleNodeGroundFundamentalDifferential R D B b →
      e = actualEtaleNodeGroundAdjunctionComparison R C D B a b :=
  (existsUnique_actualEtaleNodeGroundAdjunctionComparison R C B a D b).choose_spec.2

variable (H : Type) [CommRing H] [Algebra R H] [Algebra H B] [IsScalarTower R H B]
  [Algebra.FormallyEtale R H] (c : H) [Algebra (A H c) B] [IsScalarTower H (A H c) B] [Algebra.Etale (A H c) B]

/-- On the same genuine affine triple overlap, the canonical transition
through the middle chart is the direct one. -/
theorem actualEtaleNodeGroundAdjunctionComparison_cocycle :
    letI := actualUniversalNodeNativeAdjunctionModule C a
    letI := actualUniversalNodeNativeAdjunctionModule D b
    letI := actualUniversalNodeNativeAdjunctionModule H c
    actualEtaleNodeGroundAdjunctionComparison R C D B a b ≪≫ₗ
      actualEtaleNodeGroundAdjunctionComparison R D H B b c =
        actualEtaleNodeGroundAdjunctionComparison R C H B a c := by
  let := actualUniversalNodeNativeAdjunctionModule C a
  let := actualUniversalNodeNativeAdjunctionModule D b
  let := actualUniversalNodeNativeAdjunctionModule H c
  apply actualEtaleNodeGroundAdjunctionComparison_eq R C H B a c
  apply LinearMap.ext
  intro x
  let e₀₁ := actualEtaleNodeGroundAdjunctionComparison R C D B a b
  let e₁₂ := actualEtaleNodeGroundAdjunctionComparison R D H B b c
  have h₀₁ := DFunLike.congr_fun (actualEtaleNodeGroundAdjunctionComparison_fundamental R C D B a b) x
  have h₁₂ := DFunLike.congr_fun (actualEtaleNodeGroundAdjunctionComparison_fundamental R D H B b c) x
  change e₁₂ (e₀₁ (actualEtaleNodeGroundFundamentalDifferential R C B a x)) =
    actualEtaleNodeGroundFundamentalDifferential R H B c x
  exact (congrArg e₁₂ h₀₁).trans h₁₂

end WP.AlgebraicGeometry.UniversalSmoothing
