import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceOpenProjection
/-! Source properties on the local model and its special fibre. -/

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

variable {k : Type} [Field k]
    [Algebra k[X] U] [Algebra k[X] S] [IsScalarTower k[X] U S]
    [IsLocalization.AtPrime S (centre k)] [Algebra.HasGoingDown A B]
    [_root_.IsReduced (U ⊗[A] B)] [_root_.IsReduced B]


local notation "T" => R ⊗[A] B

variable {V : Type} [CommRing V]
    [Algebra V[X] A] [Algebra V[X] R] [IsScalarTower V[X] A R]
    (f : V →+* k) [IsLocalization.AtPrime R (above f)]
    (p : V[X]) [IsLocalization.Away p A] [IsLocalization.Away (p.map f) U]
    (hp : IsUnit (p.eval 0))

include U f hp in
theorem local_properties :
    Algebra.HasGoingDown R (T) ∧ _root_.IsReduced (T) ∧ _root_.IsReduced (H) := by
  obtain ⟨h₁,h₂⟩ := special_locus f p hp
  let M := Algebra.algebraMapSubmonoid A (above f).primeCompl
  let N := Algebra.algebraMapSubmonoid U (centre k).primeCompl
  let _ : IsLocalization M R := localize_open _ p h₁
  let _ : IsLocalization N S := localize_open _ (p.map f) h₂
  obtain ⟨a,_,hb⟩ := local_square (A := A) (B := B) (S := S) (R := R) N
  exact ⟨down_local M,open_reduced M,isReduced_localizationPreserves
    (Algebra.algebraMapSubmonoid (D) N) (H) inferInstance⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
