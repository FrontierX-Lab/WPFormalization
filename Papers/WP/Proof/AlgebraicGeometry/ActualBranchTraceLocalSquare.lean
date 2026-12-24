import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceResidualKernel
/-! Closed fibres commute with localization along the line. -/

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

set_option maxHeartbeats 1100000 in
-- Pasting the two base-change squares identifies the bottom row with a localization.
theorem local_square (M : Submonoid U) [IsLocalization M S] :
    ∃ _ : Algebra (D) (H), IsScalarTower U (D) (H) ∧
      IsLocalization (Algebra.algebraMapSubmonoid (D) M) (H) := by
  let _ : Algebra B (H) := ((algebraMap (R ⊗[A] B) (H)).comp
    (algebraMap B (R ⊗[A] B))).toAlgebra
  let _ : IsScalarTower B (R ⊗[A] B) (H) := .of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower A (R ⊗[A] B) (H) := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A R (R ⊗[A] B),
      ← IsScalarTower.algebraMap_apply R (R ⊗[A] B) (H),
      IsScalarTower.algebraMap_apply A S (H), IsScalarTower.algebraMap_apply A R S,
      ← IsScalarTower.algebraMap_apply R S (H)]
  let _ : IsScalarTower A B (H) := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply B (R ⊗[A] B) (H),
      ← IsScalarTower.algebraMap_apply A B (R ⊗[A] B),
      ← IsScalarTower.algebraMap_apply A (R ⊗[A] B) (H)]
  have hp : Algebra.IsPushout A S B (H) :=
    (Algebra.IsPushout.comp_iff A R B (R ⊗[A] B)).mpr inferInstance
  let _ : IsScalarTower A U (H) := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply U S (H), ← IsScalarTower.algebraMap_apply A U S,
      ← IsScalarTower.algebraMap_apply A S (H)]
  let l := IsScalarTower.toAlgHom A U (H)
  let r := IsScalarTower.toAlgHom A B (H)
  let i := Algebra.pushoutDesc (D) l r (fun _ _ => mul_comm _ _)
  let a : Algebra (D) (H) := i.toRingHom.toAlgebra
  let _ : IsScalarTower A (D) (H) := .of_algebraMap_eq fun x => (i.commutes x).symm
  let _ : IsScalarTower U (D) (H) := .of_algebraMap_eq fun x =>
    (Algebra.pushoutDesc_left (D) l r (fun _ _ => mul_comm _ _) x).symm
  let _ : IsScalarTower B (D) (H) := .of_algebraMap_eq fun x =>
    (Algebra.pushoutDesc_right (D) l r (fun _ _ => mul_comm _ _) x).symm
  exact ⟨a,inferInstance,(Algebra.isLocalization_iff_isPushout M S).mpr
    ((Algebra.IsPushout.comp_iff A U B (D)).mp hp).symm⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
