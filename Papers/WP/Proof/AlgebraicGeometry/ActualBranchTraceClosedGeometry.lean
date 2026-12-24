import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceOriginGeometry
/-! Applying local trace estimates to the original affine closed fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function TensorProduct AlgebraicGeometry WP.Geometry.Prestable Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {A R U S B : Type} [CommRing A] [CommRing R] [CommRing S] [CommRing U] [CommRing B]
    [Algebra A U] [Algebra A R] [Algebra A B] [Algebra A S] [Algebra U S] [Algebra R S]
    [IsScalarTower A U S] [IsScalarTower A R S]

attribute [local instance] Algebra.TensorProduct.rightAlgebra
local notation "H" => S ⊗[R] (R ⊗[A] B)
local notation "D" => U ⊗[A] B

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra k U] [Algebra k S]
    [Algebra k[X] U] [Algebra k[X] S] [IsScalarTower k k[X] U] [IsScalarTower k k[X] S]
    [IsScalarTower k U S] [IsScalarTower k[X] U S] [IsDomain S]
    [IsLocalization.AtPrime S (centre k)] (s : k[X]) [IsLocalization.Away s U]
    (hs : s ∈ (centre k).primeCompl) [Module.Finite A B] [Algebra.HasGoingDown A B]
    [_root_.IsReduced (U ⊗[A] B)] (hu : Surjective (algebraMap A U))

local notation "x₀" => algebraMap k[X] U X
local notation "x₁" => algebraMap k[X] S X

include hs hu in
theorem closed_geometry
    (h : (∀ f : Dual S (H), ∃ x, ∀ y, Algebra.trace S (H) (x * y) = x₁ * f y) ∨
      ((∃ q : (H), q ^ 2 = (algebraMap S (H) (x₁)) ^ 2 ∧ Clears S q) ∧
        ∀ v : (D) →ₐ[k] k, v (algebraMap U (D) (x₀)) = 0 →
          IntegralCover.TwoBranches (RingHom.ker v.toRingHom)))
    (v : (D) →ₐ[k] k) (hv : v (algebraMap U (D) (x₀)) = 0) :
    SmoothAt (Spec.algebraMap k (D)) (rational v) ∨
      Nonempty (NodeNeighbourhood (Spec.algebraMap k (D)) (rational v)) := by
  let M := Algebra.algebraMapSubmonoid U (centre k).primeCompl
  let _ : IsLocalization M S := localize_open _ s hs
  obtain ⟨a,ha,hb⟩ := local_square (A := A) (B := B) (S := S) (R := R) M
  let _ : Algebra.HasGoingDown U (D) := closed_going_down hu
  let _ : IsScalarTower k (D) (H) := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k U (D), ← IsScalarTower.algebraMap_apply U (D) (H),
      IsScalarTower.algebraMap_apply k S (H),IsScalarTower.algebraMap_apply k U S,
      ← IsScalarTower.algebraMap_apply U S (H)]
  exact origin_geometry s hs h v hv

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
