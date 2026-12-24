import Papers.WP.Proof.AlgebraicGeometry.ActualFiveMarkedOrigin

import Papers.WP.Proof.AlgebraicGeometry.ActualRationalSmoothTwoComponentScheme

/-! Closed strata of the stack of stable rational curves with five labelled sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.MarkedCurves.FiveChart

variable (K : Type) [Field K]


variable {L : Type} [Field L] (r : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))

theorem origin_comp :
    r ≫ origin K (𝟙 _) = origin K r := by
  have h : (Spec.preimage r).hom.comp (zeroMap K (𝟙 _)) = zeroMap K r := by
    apply hom_ext
    · rw [zeroMap, zeroMap, RingHom.comp_assoc, evaluate_ground, evaluate_ground,
        Spec.preimage_id]
      rfl
    intro i
    rw [RingHom.comp_apply, zeroMap, zeroMap, evaluate_coord, map_zero, evaluate_coord]
  unfold origin
  conv_lhs => lhs; rw [← Spec.map_preimage r]
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext h)

def corner (π : Equiv.Perm (Fin 5)) :=
  cartesianStableFamily (relabelStableFamily (family K) π) (origin K (𝟙 _))

def corner_iso (π : Equiv.Perm (Fin 5)) :
    cartesianStableFamily (corner K π) r ≅
      cartesianStableFamily (relabelStableFamily (family K) π) (origin K r) :=
  ((cartesianStableFamilyComposition (origin K (𝟙 _)) r).app _) ≪≫
    eqToIso (congrArg (cartesianStableFamily _) (origin_comp K r))

variable {S : Scheme.{0}} (D : StableMarkedCurveFamily S 0 5)
    (y : Spec (CommRingCat.of L) ⟶ S)

theorem corner_classification [IsAlgClosed L]
    (hc : Nat.card (IrreducibleComponent (pullback D.prestable.projection y)) = 3) :
    ∃ π : Equiv.Perm (Fin 5), Nonempty (cartesianStableFamily D y ⟶
      cartesianStableFamily (corner K π) r) := by
  obtain ⟨π, ⟨e⟩⟩ := origin_classification K r D y hc
  exact ⟨π, ⟨e ≫ (corner_iso K r π).inv⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.FiveChart
