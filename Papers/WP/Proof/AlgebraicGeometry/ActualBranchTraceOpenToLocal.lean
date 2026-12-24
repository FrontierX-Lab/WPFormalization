import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceClosedPullback
import Mathlib.RingTheory.PolynomialAlgebra

/-! Compatible actions of the basic open and the localized polynomial ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Polynomial TensorProduct AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

open IsLocalRing

variable {V k A U : Type} [CommRing V] [Field k] [CommRing A] [CommRing U]
    [Algebra V k] [Algebra V A] [Algebra V[X] A] [IsScalarTower V V[X] A]
    [Algebra k U] [Algebra k[X] U] [IsScalarTower k k[X] U]
    (p : V[X]) [IsLocalization.Away p A] [IsLocalization.Away (p.map (algebraMap V k)) U]

variable [Algebra A U]
    (he : ∀ b : V[X], algebraMap A U (algebraMap V[X] A b) =
      algebraMap k[X] U (b.map (algebraMap V k)))

theorem away_local {C R L : Type} [CommRing C] [CommRing R] [CommRing L]
    [Algebra C R] [Algebra C L] (s : C) [IsLocalization.Away s R]
    (P : Ideal C) [P.IsPrime] [IsLocalization.AtPrime L P] (hs : s ∈ P.primeCompl) :
    ∃ _ : Algebra R L, IsScalarTower C R L := by
  have hu : IsUnit (algebraMap C L s) :=
    IsLocalization.map_units L (⟨s,hs⟩ : P.primeCompl)
  let j : R →+* L := IsLocalization.Away.lift s hu
  let a := j.toAlgebra
  exact ⟨a,.of_algebraMap_eq fun r =>
    (IsLocalization.Away.lift_eq (S := R) s hu r).symm⟩

variable (hs : IsUnit (p.eval 0)) (hf : Surjective (algebraMap V k))
    {R S : Type} [CommRing R] [CommRing S] [Algebra V[X] R] [Algebra k[X] S]
    [IsLocalization.AtPrime R (above (algebraMap V k))] [IsLocalization.AtPrime S (centre k)]

omit [Algebra V A] [IsScalarTower V V[X] A] [Algebra k U] [IsScalarTower k k[X] U] in
include hs hf he in
theorem open_to_local :
    ∃ (_ : Algebra A R) (_ : Algebra U S) (_ : Algebra R S) (_ : Algebra A S),
      IsScalarTower V[X] A R ∧ IsScalarTower k[X] U S ∧
      IsScalarTower A U S ∧ IsScalarTower A R S ∧
      ∀ b : V[X], algebraMap R S (algebraMap V[X] R b) =
        algebraMap k[X] S (b.map (algebraMap V k)) := by
  obtain ⟨h₁,h₂⟩ := special_locus (algebraMap V k) p hs
  obtain ⟨a,ha⟩ := away_local (R := A) (L := R) p _ h₁
  obtain ⟨u,hu⟩ := away_local (R := U) (L := S) _ _ h₂
  obtain ⟨j,_,hj⟩ := above_lift (R := R) (S := S) (algebraMap V k) hf
  let r := j.toAlgebra
  let v := (j.comp (algebraMap A R)).toAlgebra
  refine ⟨a,u,r,v,ha,hu,IsScalarTower.of_algebraMap_eq' ?_,.of_algebraMap_eq fun _ => rfl,hj⟩
  apply IsLocalization.ringHom_ext (Submonoid.powers p)
  apply RingHom.ext
  intro b
  change j (algebraMap A R (algebraMap V[X] A b)) = algebraMap U S (algebraMap A U _)
  rw [← IsScalarTower.algebraMap_apply V[X] A R, hj, he,
    ← IsScalarTower.algebraMap_apply k[X] U S]

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
