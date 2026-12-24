import Papers.WP.Proof.Geometry.Node.NodeTotalQuotient
import Mathlib.RingTheory.Polynomial.IsIntegral

/-! Over an actual field the two polynomial branches are normal domains.
Their product is integrally closed in its actual total quotient ring, and is
the integral closure of the node in that same ring. No normality is assumed.
-/
noncomputable section
namespace WP.Geometry.NodeNormalization
open Polynomial NodeAlgebra NodeBranchFinite
open scoped WP.Geometry.NodeBranchFinite WP.Geometry.NodeNormalization

variable (K : Type*) [Field K]

theorem polynomial_integrallyClosed : IsIntegrallyClosed K[X] := inferInstance

theorem product_integrallyClosedIn :
    IsIntegrallyClosedIn (BranchProduct K) (BranchFractions K) := by
  apply isIntegrallyClosedIn_iff.mpr
  refine ⟨fractionInclusion_injective K, ?_⟩
  intro z hz
  have h1 : IsIntegral K[X] z.1 := hz.map_of_comp_eq
    (RingHom.fst K[X] K[X]) (RingHom.fst (FractionRing K[X]) (FractionRing K[X])) rfl
  have h2 : IsIntegral K[X] z.2 := hz.map_of_comp_eq
    (RingHom.snd K[X] K[X]) (RingHom.snd (FractionRing K[X]) (FractionRing K[X])) rfl
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h1
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h2
  exact ⟨(p, q), Prod.ext hp hq⟩

theorem product_integrallyClosed : IsIntegrallyClosed (BranchProduct K) := by
  let := product_isFractionRing K
  exact (isIntegrallyClosed_iff_isIntegrallyClosedIn (BranchFractions K)).mpr
    (product_integrallyClosedIn K)

/-- The actual branch product is the integral closure in the node's total quotient ring. -/
theorem node_integralClosure :
    IsIntegralClosure (BranchProduct K) (CoordinateRing K) (BranchFractions K) := by
  let := product_integrallyClosedIn K
  let : Algebra.IsIntegral (CoordinateRing K) (BranchProduct K) := ⟨branch_integral K⟩
  exact IsIntegralClosure.of_isIntegrallyClosedIn

theorem node_integral_iff (z : BranchFractions K) :
    IsIntegral (CoordinateRing K) z ↔ ∃ p : BranchProduct K, fractionInclusion K p = z := by
  let := node_integralClosure K
  exact IsIntegralClosure.isIntegral_iff

theorem complexNode_integralClosure :
    IsIntegralClosure (BranchProduct ℂ) (CoordinateRing ℂ) (BranchFractions ℂ) :=
  node_integralClosure ℂ

end WP.Geometry.NodeNormalization
