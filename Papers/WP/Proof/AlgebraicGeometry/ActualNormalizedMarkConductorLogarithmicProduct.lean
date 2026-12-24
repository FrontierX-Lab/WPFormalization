import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealProductHom
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedMarkedDivisorComparison

/-! An original normalized affine chart compares the genuine iterated
mark and conductor twists to the Hom of its whole special divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable
open scoped BigOperators

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev v := Sigma.ι (fun k ↦ N e k) j ≫ actualReducedCurveComponentNormalizationMap e
private abbrev d := actualNormalizedComponentConductorι q e j

variable (U : (N e j).affineOpens)
private abbrev A := Γ(N e j, U.val)
private abbrev C := (d q e j).ker.ideal U
private abbrev J : Ideal (A e j U) := ∏ k, ((s k).ker.comap (v e j)).ideal U

set_option maxRecDepth 2300 in
set_option maxHeartbeats 1500000 in
-- Use the exact original ideals on the same affine normalized component.
/-- The original conductor and ordered-mark logarithmic factors
combine into the direct Hom of the original special divisor on a
genuine affine chart where the marked divisor has a regular frame. -/
def actualNormalizedMarkConductorLogarithmicProductIso
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hSmooth : ∀ k, SmoothAt q (s k (IsLocalRing.closedPoint K)))
    (hDisjoint : Pairwise fun k l ↦ Disjoint (Set.range (s k)) (Set.range (s l)))
    (a : A e j U) (ha : J e s j U = Ideal.span {a}) (hReg : IsRegular a)
    (M : Type) [AddCommGroup M] [Module (A e j U) M] :
    (J e s j U →ₗ[A e j U] (C q e j U →ₗ[A e j U] M)) ≃ₗ[A e j U]
      ((actualNormalizedComponentSpecialDivisorι q e s j hMark).ker.ideal U →ₗ[A e j U] M) := by
  let R := A e j U
  let α := LinearEquiv.ofEq (Ideal.span ({a} : Set R) : Submodule R R)
    (J e s j U : Submodule R R) ha.symm
  have hProd : (actualNormalizedComponentSpecialDivisorι q e s j hMark).ker.ideal U =
      Ideal.span {a} * C q e j U := by
    rw [actualNormalizedComponentSpecialDivisor_ideal_eq_product q e s j hMark hNodal
      hSmooth hDisjoint U]
    change C q e j U * J e s j U = _
    rw [ha, mul_comm]
  let β := LinearEquiv.ofEq ((Ideal.span ({a} : Set R) * C q e j U : Ideal R) : Submodule R R)
    ((actualNormalizedComponentSpecialDivisorι q e s j hMark).ker.ideal U : Submodule R R)
    hProd.symm
  exact LinearEquiv.congrLeft (C q e j U →ₗ[R] M) R α.symm ≪≫ₗ
    actualCartierMark_conductorHomProduct R a hReg (C q e j U) M ≪≫ₗ
    LinearEquiv.congrLeft M R β

end WP.AlgebraicGeometry.MarkedCurves
