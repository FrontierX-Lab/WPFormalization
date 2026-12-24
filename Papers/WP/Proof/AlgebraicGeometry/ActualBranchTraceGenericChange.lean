import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceOpenToLocal
/-! Iterated localization of the covering algebra, preserving the original functions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {A R U S B : Type} [CommRing A] [CommRing R] [CommRing S] [CommRing U] [CommRing B]
    [Algebra A U] [Algebra A R] [Algebra A B] [Algebra A S] [Algebra U S] [Algebra R S]
    [IsScalarTower A U S] [IsScalarTower A R S]

attribute [local instance] Algebra.TensorProduct.rightAlgebra
local notation "H" => S ⊗[R] (R ⊗[A] B)
local notation "D" => U ⊗[A] B

local notation "T" => R ⊗[A] B

set_option maxHeartbeats 1300000 in
-- The agreement on functions is used for the two branches of a quadratic chart.
theorem generic_change (M : Submonoid U) [IsLocalization M S] :
    ∃ _ : Algebra (D) (H), IsScalarTower U (D) (H) ∧
      IsLocalization (Algebra.algebraMapSubmonoid (D) M) (H) ∧
      ∀ b : B, algebraMap (D) (H) (1 ⊗ₜ[A] b) = 1 ⊗ₜ[R] (1 ⊗ₜ[A] b) := by
  let _ : Algebra B (H) := .compHom _ (algebraMap B (T))
  let _ : IsScalarTower B (T) (H) := .of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower A (T) (H) := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A R (T),← IsScalarTower.algebraMap_apply R (T) (H),
      IsScalarTower.algebraMap_apply A S (H), IsScalarTower.algebraMap_apply A R S,
      ← IsScalarTower.algebraMap_apply R S (H)]
  let _ : IsScalarTower A B (H) := .to₁₂₄ _ _ (T) _
  let _ : IsScalarTower A U (H) := .to₁₂₄ _ _ S _
  let l := IsScalarTower.toAlgHom A U (H)
  let r := IsScalarTower.toAlgHom A B (H)
  let i := Algebra.pushoutDesc (D) l r (fun _ _ => mul_comm _ _)
  let a : Algebra (D) (H) := i.toRingHom.toAlgebra
  let _ : IsScalarTower A (D) (H) := .of_algebraMap_eq fun x => (i.commutes x).symm
  let _ : IsScalarTower U (D) (H) := .of_algebraMap_eq fun x =>
    (Algebra.pushoutDesc_left (D) l r (fun _ _ => mul_comm _ _) x).symm
  let _ : IsScalarTower B (D) (H) := .of_algebraMap_eq fun x =>
    (Algebra.pushoutDesc_right (D) l r (fun _ _ => mul_comm _ _) x).symm
  have hp : Algebra.IsPushout A S B (H) :=
    (Algebra.IsPushout.comp_iff A R B (T)).mpr inferInstance
  exact ⟨a,inferInstance,(Algebra.isLocalization_iff_isPushout M S).mpr
    ((Algebra.IsPushout.comp_iff A U B (D)).mp hp).symm,fun b =>
    (IsScalarTower.algebraMap_apply B (D) (H) b).symm⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
