import Papers.WP.Proof.AlgebraicGeometry.ActualPencilChartTransport

/-! The two algebra maps of a chart comparison agree on the entire overlap.
Inverting the coordinate on the first chart suffices to recover the second. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves.SocleCover

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.ChartTransfer

variable {X Z : Scheme.{0}} {A ι : Type} [CommRing A]
    {q : X ⟶ Spec (CommRingCat.of A)} {r : Z ⟶ Spec (CommRingCat.of A)}
    {P : Coordinates Z} {Q : Coordinates X} {d : ι → ℕ} {o : ι}
    {B : AffineFrame r P d o} {E : AffineFrame q Q d o} (H : ChartTransfer B E)

local notation "L" => left Q.U Q.V
local notation "M" => right Q.U Q.V
local notation "J" => left P.U P.V
local notation "N" => right P.U P.V

private theorem constants (q : X ⟶ Spec (CommRingCat.of A)) (U V : X.Opens) (a : A) :
    right U V (affineGroundConstants q V a) = left U V (affineGroundConstants q U a) :=
  (ConcreteCategory.congr_hom (affineGroundConstants_restrict q inf_le_right) a).trans
    (ConcreteCategory.congr_hom (affineGroundConstants_restrict q inf_le_left) a).symm

theorem overlap :
    ∃ w : Γ(X, Q.U ⊓ Q.V) →+* Γ(Z, P.U ⊓ P.V),
      w.comp L = (J).comp H.u ∧ w.comp M = (N).comp H.v := by
  let _ := (L).toAlgebra
  let _ : IsLocalization.Away Q.g Γ(X, Q.U ⊓ Q.V) :=
    Q.affineU.isLocalization_of_eq_basicOpen Q.g (homOfLE inf_le_left) Q.basicU.symm
  have hu := IsUnit.of_mul_eq_one _ P.reciprocal
  have he : IsUnit (((J).comp H.u) Q.g) := by rw [RingHom.comp_apply, H.ug]; exact hu
  let w := IsLocalization.Away.lift (S := Γ(X, Q.U ⊓ Q.V)) Q.g he
  have hw (a) : w (L a) = J (H.u a) := IsLocalization.Away.lift_eq _ he a
  refine ⟨w, RingHom.ext hw, E.basisV.ring_ext _ _ ?_ ?_ ?_⟩
  · intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, H.cv, constants, hw, H.cu, constants r]
  · apply hu.mul_left_cancel
    have h := congrArg w Q.reciprocal
    rw [map_mul, hw, H.ug, map_one] at h
    rw [RingHom.comp_apply, RingHom.comp_apply, H.vf, h, P.reciprocal]
  · intro i
    apply (hu.pow (d i)).mul_left_cancel
    have h : w (L (E.x i)) = w (L Q.g ^ d i * M (E.y i)) := congrArg w (E.match_on i)
    rw [map_mul, map_pow, hw, hw, H.ug, H.ux] at h
    rw [RingHom.comp_apply, RingHom.comp_apply, H.vy, ← h]
    exact B.match_on i

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.ChartTransfer
