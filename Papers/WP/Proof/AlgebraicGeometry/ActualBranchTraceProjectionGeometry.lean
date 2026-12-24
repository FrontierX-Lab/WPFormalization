import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceProjectionBound
/-! A geometric conclusion directly from the two generic trace estimates. -/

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

include hp hf hk he hi hu

set_option maxHeartbeats 1700000 in
-- Both alternatives take place on the same basic open, including its residue points.
theorem projection_geometry
    (h : Clears L (algebraMap L (G) (algebraMap R L (x₂))) ∨
      ((∃ (q : (T)) (d : R), algebraMap R S d = 0 ∧
          q ^ 2 + algebraMap R (T) d = (algebraMap R (T) (x₂)) ^ 2 ∧
          Clears L ((1 : L) ⊗ₜ[R] q)) ∧
        ∀ v : (D) →ₐ[k] k, v (algebraMap U (D) (x₀)) = 0 →
          IntegralCover.TwoBranches (RingHom.ker v.toRingHom)))
    (v : (D) →ₐ[k] k) (hv : v (algebraMap U (D) (x₀)) = 0) :
    SmoothAt (Spec.algebraMap k (D)) (rational v) ∨
      Nonempty (NodeNeighbourhood (Spec.algebraMap k (D)) (rational v)) := by
  have hx : algebraMap R S (x₂) = x₁ := by rw [he,map_X]
  have hr (x : R) : (1 : S) ⊗ₜ[R] (algebraMap R (T) x) =
      algebraMap S (H) (algebraMap R S x) := by
    rw [Algebra.algebraMap_eq_smul_one,← smul_tmul,Algebra.smul_def,mul_one]
    rfl
  have hb (q : (T)) := projection_bound (U := U) f p hp hf hk he hi (q := q)
  apply closed_geometry (R := R) (S := S) (p.map f) (special_locus f p hp).2 hu _ v hv
  rcases h with h | ⟨⟨q,d,hd,hq,h⟩,ht⟩
  · have hg : Clears L ((1 : L) ⊗ₜ[R] (algebraMap R (T) (x₂))) := by
      rw [Algebra.algebraMap_eq_smul_one,← smul_tmul,Algebra.smul_def,mul_one]
      exact h
    have hc := hb _ hg
    rw [hr,hx] at hc
    left
    intro a
    obtain ⟨x,he⟩ := hc a
    exact ⟨x,fun y => by rw [he,← Algebra.smul_def,map_smul,smul_eq_mul]⟩
  · refine Or.inr ⟨⟨1 ⊗ₜ[R] q,?_,hb q h⟩,ht⟩
    have e := congrArg (Algebra.TensorProduct.includeRight (R := R) (A := S)) hq
    rw [map_add,map_pow,map_pow] at e
    change ((1 : S) ⊗ₜ[R] q)^2 + 1 ⊗ₜ[R] (algebraMap R (T) d) =
      ((1 : S) ⊗ₜ[R] (algebraMap R (T) (x₂)))^2 at e
    rwa [hr,hr,hd,hx,map_zero,add_zero] at e

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
