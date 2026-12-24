import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceLocalProperties
/-! Specializing the trace denominator of the actual localized projection. -/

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

variable {k : Type} [Field k] [CharZero k] [Algebra k S]
    [Algebra k[X] U] [Algebra k[X] S]
    [IsScalarTower k[X] U S] [IsDomain S]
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

include U hp hf hk he hi in
theorem projection_bound {q : (T)}
    (h : Clears L ((1 : L) ⊗ₜ[R] q)) : Clears S ((1 : S) ⊗ₜ[R] q) := by
  obtain ⟨j,hj,hj',hz⟩ := chart_residue (R := R) (S := S) f hf hk
  have hj'' : j = algebraMap R S := by
    apply IsLocalization.ringHom_ext (above f).primeCompl
    exact RingHom.ext fun a => (hj' a).trans (he a).symm
  rw [hj''] at hj hz
  let _ := IsLocalization.AtPrime.isLocalRing R (above f)
  let _ : ValuationRing S := centre_val (k := k)
  let _ : CharZero S := charZero_of_injective_algebraMap (algebraMap k S).injective
  obtain ⟨ha,hb,hc⟩ := local_properties (A := A) (B := B) (S := S) (R := R) (U := U) f p hp
  let _ : Free R (T) := chart_free (above f).primeCompl hz hj
  exact chart_clears (above f).primeCompl hz hj hi h

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
