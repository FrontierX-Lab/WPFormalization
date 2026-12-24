import Papers.WP.Proof.AlgebraicGeometry.ActualPencilReducedInfinitesimalExact

/-! The size of the infinitesimal moduli of an algebra with monogenic discriminant fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

variable {S A : Type} [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
    [Algebra S A] [IsScalarTower R S A] {d : R}

namespace Reduction

variable (Q : Reduction R B S A d)
local notation "r" => algebraMap R S

variable (h : Denominator R B d) [Module.Free R B]

/-- Infinitesimal deformations are the derivations of the discriminant fibre.
The isomorphism uses the chosen equation cutting out that fibre. -/
def infinitesimal : Deformations R B ≃ₗ[R] vectors S A :=
  (Submodule.quotEquivOfEq _ _ (Q.variation_ker h).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (Q.variation_surjective h))

def traceDefect : TraceDefect R B ≃ₗ[R] TraceDefect S A :=
  (Submodule.quotEquivOfEq _ _ (Q.defect_ker h).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ Q.defect_surjective)

end Reduction

variable {K S A : Type} [Field K] [CommRing S] [CommRing A]
    [Algebra K S] [Algebra K A] [Algebra S A] [IsScalarTower K S A]
    [Module.Free S A] [Module.Finite S A] [Module.Finite K A]

theorem traceKernel_dimension :
    finrank K (LinearMap.ker (Algebra.traceForm S A)) = finrank K (TraceDefect S A) := by
  classical
  let e := ((Module.Free.chooseBasis S A).toDualEquiv).restrictScalars K
  let _ : Module.Finite K (Dual S A) := Module.Finite.equiv e
  let f := Algebra.traceForm S A
  have h := LinearMap.finrank_range_add_finrank_ker (f.restrictScalars K)
  rw [LinearMap.range_restrictScalars, LinearMap.ker_restrictScalars] at h
  have ht := Submodule.finrank_quotient_add_finrank (f.range.restrictScalars K)
  change finrank K f.range + finrank K f.ker = finrank K A at h
  change finrank K (TraceDefect S A) + finrank K f.range = finrank K (Dual S A) at ht
  rw [← e.finrank_eq] at ht
  rw [add_comm] at h
  exact Nat.add_right_cancel (h.trans ht.symm)

theorem reduced_dimension [Nontrivial S] {p : S[X]} (hp : p.Monic)
    (e : AdjoinRoot p ≃ₐ[S] A) :
    finrank K (vectors S A) = finrank K (TraceDefect S A) :=
  ((Monic.vectorKernel hp e).restrictScalars K).finrank_eq.trans traceKernel_dimension

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
