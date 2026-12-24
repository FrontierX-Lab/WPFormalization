import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceSmoothProjection
/-! The unramified cover of the quadratic projection above a crossing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function TensorProduct AlgebraicGeometry WP.Geometry.Prestable Polynomial Module

open IsLocalRing
open scoped nonZeroDivisors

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
    [IsLocalization.AtPrime S (centre k)] [Module.Finite A B] [Algebra.HasGoingDown A B]
    [_root_.IsReduced (U ⊗[A] B)] [_root_.IsReduced B]

local notation "x₀" => algebraMap k[X] U X
local notation "x₁" => algebraMap k[X] S X

local notation "T" => R ⊗[A] B

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Algebra V R]
    [Algebra V[X] A] [Algebra V[X] R] [IsScalarTower V[X] A R] [IsScalarTower V V[X] R]
    (f : V →+* k) [IsLocalization.AtPrime R (above f)]
    (p : V[X]) [IsLocalization.Away p A] [IsLocalization.Away (p.map f) U]
    (hp : IsUnit (p.eval 0))

variable [IsDomain R] (hf : Surjective f) (hk : RingHom.ker f = maximalIdeal V)
    (he : ∀ a : V[X], algebraMap R S (algebraMap V[X] R a) = algebraMap k[X] S (a.map f))
    {L : Type} [CommRing L] [Algebra R L]
    [IsLocalization (Algebra.algebraMapSubmonoid R V⁰) L] (hi : Injective (algebraMap R L))

local notation "x₂" => algebraMap V[X] R X
local notation "G" => L ⊗[R] (R ⊗[A] B)

variable (hu : Surjective (algebraMap A U))

open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent IntegralCover

include hp hf hk he hi hu

set_option maxHeartbeats 1600000 in
-- The specialization of the discriminant factor is the square of the parameter.
theorem crossing_projection {P : Type} [CommRing P] [Algebra V P] (d : V)
    (hd : d ∈ maximalIdeal V)
    [Algebra P L] [Algebra P (NodeRing V d)] [IsScalarTower V P (NodeRing V d)]
    [Algebra (L ⊗[P] NodeRing V d) (G)]
    [IsScalarTower L (L ⊗[P] NodeRing V d) (G)]
    [Algebra.FormallyUnramified (L ⊗[P] NodeRing V d) (G)]
    (x : P) (hx : algebraMap P (NodeRing V d) x = nodeX d + nodeY d)
    (w : NodeRing V d →ₐ[V] (T))
    (hw : w (nodeX d + nodeY d) = algebraMap R (T) (x₂))
    (hg : (1 : L) ⊗ₜ[R] w (nodeX d - nodeY d) =
      algebraMap (L ⊗[P] NodeRing V d) (G) (1 ⊗ₜ[P] (nodeX d - nodeY d)))
    (ht : ∀ v : (D) →ₐ[k] k, v (algebraMap U (D) (x₀)) = 0 →
      TwoBranches (RingHom.ker v.toRingHom))
    (v : (D) →ₐ[k] k) (hv : v (algebraMap U (D) (x₀)) = 0) :
    SmoothAt (Spec.algebraMap k (D)) (rational v) ∨
      Nonempty (NodeNeighbourhood (Spec.algebraMap k (D)) (rational v)) := by
  let _ : Free R (T) := source_free (U := U) f p hp hf hk he
  refine projection_geometry (B := B) f p hp hf hk he hi hu
    (Or.inr ⟨⟨w (nodeX d - nodeY d),4 * algebraMap V R d,?_,?_,?_⟩,ht⟩) v hv
  · have hfd : f d = 0 := RingHom.mem_ker.mp (by rw [hk]; exact hd)
    rw [map_mul,IsScalarTower.algebraMap_apply V V[X] R,he]
    change _ * algebraMap k[X] S ((C d).map f) = _
    rw [map_C,hfd,map_zero,map_zero,mul_zero]
  · rw [← hw,map_mul,← IsScalarTower.algebraMap_apply V R (T),map_ofNat,
      ← w.commutes d,← node_product,map_sub,map_mul,map_add]
    ring
  · rw [hg]
    exact node_cover d x hx

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
