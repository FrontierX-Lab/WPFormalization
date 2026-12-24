import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNodeAtlas

/-! The quotient by the two branch coordinates sees exactly the smoothing divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.GRR

open NodeTensor
variable {R : Type} [CommRing R] (a : R)

local notation "T" => NodeTensor.CoordinateRing R a
abbrev baseIdeal : Ideal R := Ideal.span {a}
local notation "I" => baseIdeal a
local notation "X₁" => actualNodeOrderedCoordinate R a 0
local notation "X₂" => actualNodeOrderedCoordinate R a 1

def branchIdeal : Ideal (T) := Ideal.span {X₁,X₂}

def atNode : (T) →ₐ[R] (R ⧸ (I)) :=
  Ideal.Quotient.liftₐ (equationIdeal R a) (Polynomial.aevalAeval (0 : R ⧸ (I)) 0) (by
    change equationIdeal R a ≤ RingHom.ker (Polynomial.aevalAeval (0 : R ⧸ (I)) 0).toRingHom
    rw [equationIdeal,Ideal.span_le]
    rintro _ ⟨rfl⟩
    change Polynomial.aevalAeval (0 : R ⧸ (I)) 0 (equation R a) = 0
    rw [equation,map_sub,map_mul]
    simp [innerX,outerY])

theorem atNode_x : atNode a (X₁) = 0 := by
  rw [actualNodeOrderedCoordinate_zero]
  exact Polynomial.aevalAeval_X (0 : R ⧸ (I)) 0

theorem atNode_y : atNode a (X₂) = 0 := by
  rw [actualNodeOrderedCoordinate_one]
  exact Polynomial.aevalAeval_Y (0 : R ⧸ (I)) 0

def fromBranch : ((T) ⧸ branchIdeal a) →ₐ[R] (R ⧸ (I)) :=
  Ideal.Quotient.liftₐ (branchIdeal a) (atNode a) (by
    change branchIdeal a ≤ RingHom.ker (atNode a).toRingHom
    rw [branchIdeal,Ideal.span_le]
    intro b hb
    rcases hb with rfl | hb
    · exact atNode_x a
    rw [Set.mem_singleton_iff.mp hb]
    exact atNode_y a)

theorem branch_x : Ideal.Quotient.mk (branchIdeal a) (X₁) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))

theorem branch_y : Ideal.Quotient.mk (branchIdeal a) (X₂) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

def toBranch : (R ⧸ (I)) →ₐ[R] ((T) ⧸ branchIdeal a) :=
  Ideal.Quotient.liftₐ (I) (Algebra.ofId R ((T) ⧸ branchIdeal a)) (by
    change (I) ≤ RingHom.ker (algebraMap R ((T) ⧸ branchIdeal a))
    unfold baseIdeal
    rw [Ideal.span_le]
    rintro _ ⟨rfl⟩
    change Ideal.Quotient.mk (branchIdeal a) (algebraMap R (T) a) = 0
    have h : X₁ * X₂ = algebraMap R (T) a := by
      rw [actualNodeOrderedCoordinate_zero,actualNodeOrderedCoordinate_one]
      exact coordinate_relation R a
    rw [← h,map_mul,branch_x,zero_mul])

def branchEquiv : ((T) ⧸ branchIdeal a) ≃ₐ[R] (R ⧸ (I)) :=
  AlgEquiv.ofAlgHom (fromBranch a) (toBranch a)
    (by
      apply Ideal.Quotient.algHom_ext
      ext)
    (by
      apply Ideal.Quotient.algHom_ext
      apply Ideal.Quotient.algHom_ext
      apply (Polynomial.aevalAevalEquiv R _).symm.injective
      apply Prod.ext
      · suffices toBranch a (atNode a (X₁)) = Ideal.Quotient.mk (branchIdeal a) (X₁) by
          rw [actualNodeOrderedCoordinate_zero] at this
          exact this
        rw [atNode_x,map_zero,branch_x]
      · suffices toBranch a (atNode a (X₂)) = Ideal.Quotient.mk (branchIdeal a) (X₂) by
          rw [actualNodeOrderedCoordinate_one] at this
          exact this
        rw [atNode_y,map_zero,branch_y])

end WP.AlgebraicGeometry.UniversalSmoothing.GRR
