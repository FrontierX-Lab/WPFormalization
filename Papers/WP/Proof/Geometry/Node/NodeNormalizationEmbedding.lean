import Papers.WP.Proof.Geometry.Node.NodeIntegralClosure

/-! The actual branch product embedded in Mathlib's fixed FractionRing of the
node, and its identification with the actual integralClosure subalgebra there.
This is an algebraic normalization result, not a DM-stack construction. -/
noncomputable section
namespace WP.Geometry.NodeNormalization
open Polynomial NodeAlgebra NodeBranchFinite
open scoped nonZeroDivisors WP.Geometry.NodeBranchFinite WP.Geometry.NodeNormalization

section Domain
variable (K : Type*) [CommRing K] [IsDomain K]

def branchTotalQuotientEmbedding : BranchProduct K →+* FractionRing (CoordinateRing K) :=
  (totalQuotientEquiv K).symm.toRingHom.comp (fractionInclusion K)

scoped instance branchInTotalAlgebra :
    Algebra (BranchProduct K) (FractionRing (CoordinateRing K)) :=
  (branchTotalQuotientEmbedding K).toAlgebra

open scoped WP.Geometry.NodeNormalization

theorem branchTotalQuotientEmbedding_injective :
    Function.Injective (branchTotalQuotientEmbedding K) :=
  (totalQuotientEquiv K).symm.injective.comp (fractionInclusion_injective K)

@[simp] theorem branchTotalQuotientEmbedding_node (a : CoordinateRing K) :
    branchTotalQuotientEmbedding K (branchInclusion K a) =
      algebraMap (CoordinateRing K) (FractionRing (CoordinateRing K)) a :=
  (totalQuotientEquiv K).symm.commutes a

scoped instance nodeBranchTotalTower :
    IsScalarTower (CoordinateRing K) (BranchProduct K) (FractionRing (CoordinateRing K)) :=
  IsScalarTower.of_algebraMap_eq (fun a => (branchTotalQuotientEmbedding_node K a).symm)

@[simp] theorem totalQuotientEquiv_branchEmbedding (p : BranchProduct K) :
    totalQuotientEquiv K (branchTotalQuotientEmbedding K p) = fractionInclusion K p :=
  (totalQuotientEquiv K).apply_symm_apply _

/-- The branch-separating idempotent is an actual element of the node total quotient ring. -/
theorem branchIdempotent_fraction_relation :
    branchTotalQuotientEmbedding K (leftIdempotent K) *
      algebraMap (CoordinateRing K) (FractionRing (CoordinateRing K)) (xClass K + yClass K) =
        algebraMap (CoordinateRing K) (FractionRing (CoordinateRing K)) (xClass K) := by
  apply (totalQuotientEquiv K).injective
  rw [map_mul, totalQuotientEquiv_branchEmbedding, totalQuotientEquiv_algebraMap,
    totalQuotientEquiv_algebraMap]
  change fractionInclusion K (leftIdempotent K) *
    fractionInclusion K (branchInclusion K (xClass K + yClass K)) =
      fractionInclusion K (branchInclusion K (xClass K))
  rw [map_add, branchInclusion_x, branchInclusion_y]
  apply Prod.ext <;> simp [fractionInclusion, leftIdempotent]

theorem separator_regular : xClass K + yClass K ∈ (CoordinateRing K)⁰ := by
  rw [node_regular_iff]
  simp

end Domain
section Field
variable (K : Type*) [Field K]
open scoped nonZeroDivisors WP.Geometry.NodeNormalization

/-- The branch product is the actual integral closure in the fixed total quotient ring. -/
theorem node_fixedFractionIntegralClosure :
    IsIntegralClosure (BranchProduct K) (CoordinateRing K) (FractionRing (CoordinateRing K)) := by
  let := node_integralClosure K
  exact IsIntegralClosure.of_algEquiv (BranchProduct K)
    (totalQuotientEquiv K).symm (fun _ => rfl)

def integralClosureEquiv : BranchProduct K ≃ₐ[CoordinateRing K]
    integralClosure (CoordinateRing K) (FractionRing (CoordinateRing K)) := by
  let := node_fixedFractionIntegralClosure K
  exact IsIntegralClosure.equiv (CoordinateRing K) (BranchProduct K)
    (FractionRing (CoordinateRing K))
    (integralClosure (CoordinateRing K) (FractionRing (CoordinateRing K)))

theorem integralClosureEquiv_coe (p : BranchProduct K) :
    (integralClosureEquiv K p).val = branchTotalQuotientEmbedding K p := by
  let := node_fixedFractionIntegralClosure K
  exact IsIntegralClosure.algebraMap_equiv (CoordinateRing K) (BranchProduct K)
    (FractionRing (CoordinateRing K))
    (integralClosure (CoordinateRing K) (FractionRing (CoordinateRing K))) p

theorem complexNode_fixedFractionIntegralClosure : IsIntegralClosure (BranchProduct ℂ)
    (CoordinateRing ℂ) (FractionRing (CoordinateRing ℂ)) := node_fixedFractionIntegralClosure ℂ

def complexIntegralClosureEquiv : BranchProduct ℂ ≃ₐ[CoordinateRing ℂ]
    integralClosure (CoordinateRing ℂ) (FractionRing (CoordinateRing ℂ)) := integralClosureEquiv ℂ

end Field
end WP.Geometry.NodeNormalization
