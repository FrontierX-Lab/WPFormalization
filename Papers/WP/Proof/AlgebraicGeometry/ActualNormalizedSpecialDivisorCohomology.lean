import Papers.WP.Proof.AlgebraicGeometry.ActualRationalCoproductGlobalSections
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedStableLogarithmicDegreeBound

/-! The exact length of the actual normalized special divisor is
computed by its native vector space of structure sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1550000 in
-- Use the exact finite reduced rational coproduct and evaluate on its actual points.
/-- The actual structure sections of a finite reduced scheme over an
algebraically closed field are the field-valued functions on its points. -/
def actualFiniteReducedFieldScheme_globalSectionsLinearEquiv
    {K : Type} [Field K] [IsAlgClosed K] {D : Scheme.{0}} [IsReduced D] [Finite ↥D]
    (q : D ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] :
    (affineGroundStructureModuleSheaf q).obj.obj (op ⊤) ≃ₗ[K] (D → K) := by
  let Points (_ : ↥D) := Spec (CommRingCat.of K)
  let a := finiteReducedScheme_rationalPoint q
  let h := (finiteReducedScheme_rationalPoints_isColimit q).some
  let E : (∐ Points) ≅ D := (colimit.isColimit (Discrete.functor Points)).coconePointUniqueUpToIso h
  apply actualRationalCoproductGlobalSectionsEquiv q E
  intro i
  have hE : Sigma.ι Points i ≫ E.hom = a i :=
    (colimit.isColimit (Discrete.functor Points)).comp_coconePointUniqueUpToIso_hom h ⟨i⟩
  change (Sigma.ι Points i ≫ E.hom) ≫ q = _
  rw [hE]
  exact finiteReducedScheme_rationalPoint_ground q i

/-- The vector-space dimension of actual structure sections of a
finite reduced scheme is its number of geometric points. -/
theorem actualFiniteReducedFieldScheme_globalSections_finrank
    {K : Type} [Field K] [IsAlgClosed K] {D : Scheme.{0}} [IsReduced D] [Finite ↥D]
    (q : D ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] :
    Module.finrank K ((affineGroundStructureModuleSheaf q).obj.obj (op ⊤)) = Nat.card ↥D := by
  let _ : Fintype ↥D := Fintype.ofFinite _
  rw [(actualFiniteReducedFieldScheme_globalSectionsLinearEquiv q).finrank_eq]
  simp only [Module.finrank_pi, Nat.card_eq_fintype_card]

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] [PreconnectedSpace X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev r := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j) ≫ q

omit [PreconnectedSpace X] in
/-- The length of the original normalized special divisor is the
dimension of the actual structure sections on its closed scheme. -/
theorem actualNormalizedComponentSpecialDivisor_globalSections_finrank
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1) :
    let D := actualNormalizedComponentSpecialDivisor q e s j hMark
    let p := actualNormalizedComponentSpecialDivisorι q e s j hMark ≫ r q e j
    Module.finrank K ((affineGroundStructureModuleSheaf p).obj.obj (op ⊤)) = Nat.card ↥D := by
  intro D p
  let _ : IsReduced D := actualNormalizedComponentSpecialDivisor_isReduced q e s j hMark
  let _ : Finite ↥D := actualNormalizedComponentSpecialDivisor_finite q e s j hMark hNodal hDim
  let i := actualReducedCurveComponentι (e j)
  let ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
  let _ : IsFinite ν := actualIntegralSchemeNormalizationMap_finite (i ≫ q)
  let _ : LocallyOfFiniteType p := inferInstanceAs
    (LocallyOfFiniteType (actualNormalizedComponentSpecialDivisorι q e s j hMark ≫ ν ≫ i ≫ q))
  exact actualFiniteReducedFieldScheme_globalSections_finrank p

/-- The numerical logarithmic degree bound also uses the actual
structure-section length of the branch-and-mark divisor. -/
theorem actualNormalizedStableLogarithmicDegreeBound_structureSections
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (hMark : ∀ k, s k ≫ q = 𝟙 _) [Finite (MarkedFamilyIso q q s s)]
    {genus : ℕ} (hRange : 2 < 2 * genus + m)
    (hGenus : Module.finrank K (nativeStructureCohomology q 1) = genus) :
    let p := actualNormalizedComponentSpecialDivisorι q e s j hMark ≫ r q e j
    2 < 2 * Module.finrank K (nativeStructureCohomology (r q e j) 1) +
      Module.finrank K ((affineGroundStructureModuleSheaf p).obj.obj (op ⊤)) := by
  intro p
  rw [actualNormalizedComponentSpecialDivisor_globalSections_finrank q e s j hMark hNodal hDim]
  exact actualNormalizedStableLogarithmicDegreeBound q e s j hNodal hDim hMark hRange hGenus

end WP.AlgebraicGeometry.MarkedCurves
