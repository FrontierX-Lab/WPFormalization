import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceProjectionGeometry
/-! Unramified projections away from the only possible marked branch. -/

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

omit [IsAlgClosed k] [CharZero k] [IsScalarTower k U S] [IsScalarTower k k[X] S]
    [IsScalarTower k k[X] U] [Algebra k U] [Algebra k S] in
include U hp hf hk he in
theorem source_free : Free R (T) := by
  obtain ⟨j,hj,hj',hz⟩ := chart_residue (R := R) (S := S) f hf hk
  have hj'' : j = algebraMap R S := by
    apply IsLocalization.ringHom_ext (above f).primeCompl
    exact RingHom.ext fun a => (hj' a).trans (he a).symm
  rw [hj''] at hj hz
  let _ := IsLocalization.AtPrime.isLocalRing R (above f)
  let _ : ValuationRing S := centre_val (k := k)
  obtain ⟨ha,hb,hc⟩ := local_properties (A := A) (B := B) (S := S) (R := R) (U := U) f p hp
  exact chart_free (above f).primeCompl hz hj

include hp hf hk he hi hu

theorem marked_projection [IsDomain L] [Algebra ℚ L] [IsDedekindDomain (G)]
    [Algebra.FormallyUnramified (Localization.Away (algebraMap R L (x₂)))
      (Localization.Away (algebraMap R L (x₂)) ⊗[L] (G))]
    (v : (D) →ₐ[k] k) (hv : v (algebraMap U (D) (x₀)) = 0) :
    SmoothAt (Spec.algebraMap k (D)) (rational v) ∨
      Nonempty (NodeNeighbourhood (Spec.algebraMap k (D)) (rational v)) := by
  let _ : Free R (T) := source_free (U := U) f p hp hf hk he
  have hn : algebraMap R L (x₂) ≠ 0 := by
    intro e
    have h₁ := hi (e.trans (map_zero _).symm)
    have h₂ := congrArg (algebraMap R S) h₁
    rw [he,map_X,map_zero] at h₂
    exact X_ne_zero (centre_inj (h₂.trans (map_zero _).symm))
  exact projection_geometry (B := B) f p hp hf hk he hi hu
    (Or.inl (smooth_generic (B := G) (algebraMap R L (x₂)) hn)) v hv

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
