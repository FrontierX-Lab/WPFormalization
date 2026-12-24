import Papers.WP.Proof.AlgebraicGeometry.ActualStableGeometricNormalizedConductorComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualStableNormalizedMarkingCartierPullback
import Papers.WP.Proof.Geometry.ActualClosedIdealProductHomSheaf

/-! The true geometric stable logarithmic line on the normalization
uses the original special divisor consisting of branches and markings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {g m : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g m)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection

local instance stableGeometricDivisorProperProjection : IsProper (q F) := F.prestable.proper

omit [IsAlgClosed K] [CharZero K] in
private theorem totalNoetherian : IsNoetherian (X F) := by
  let _ := LocallyOfFiniteType.isLocallyNoetherian (q F)
  let _ := QuasiCompact.compactSpace_of_compactSpace (q F)
  exact ⟨⟩

omit [IsAlgClosed K] [CharZero K] in
private theorem totalReduced : IsReduced (X F) := by
  let _ : Flat (q F) := F.prestable.flat
  let _ : GeometricallyReduced (q F) := F.prestable.reduced
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (q F)

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (X F))

private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev hN := actualStableGeometricFamily_atWorstNodal F
private abbrev v (j : Fin (n + 1)) :=
  Sigma.ι (N F e) j ≫ actualReducedCurveComponentNormalizationMap e
private abbrev ν (j : Fin (n + 1)) [IsReduced (X F)] [IsNoetherian (X F)] :=
  actualNormalizationComponentι (q F) e j ≫ (actualGenericStalkCoproductMap (X F)).fromNormalization

omit [IsAlgClosed K] in
private theorem componentMap_eq [IsReduced (X F)] [IsNoetherian (X F)] (j : Fin (n + 1)) :
    v F e j = ν F e j := by
  rw [ν, actualNormalizationComponentι_comp_normalization]
  exact Sigma.ι_comp_desc _ _

private abbrev comparisonAt (j : Fin (n + 1)) [IsReduced (X F)] [IsNoetherian (X F)] :=
  let _ := actualNormalizedComponent_isSeparated (q F) e j (hN F)
  let C := actualNormalizedComponentCanonicalModuleFrame (q F) e j (hN F)
  (Scheme.Modules.pullback (ν F e j)).obj (actualStableCanonicalLogarithmicLine_arbitraryBase F) ≅
    homSheaf (N F e j)
      (ideal (actualNormalizedComponentSpecialDivisorι (q F) e F.prestable.marks j
        F.prestable.section_eq)) (actualCanonicalModuleAtlasLine C)

set_option maxRecDepth 3600 in
set_option maxHeartbeats 5750000 in
-- Use the real marking pullback, then uncurry the two actual ideals into their product.
/-- The original logarithmic line on every actual normalized component
is the Hom against its genuine branch and marking divisor. -/
def actualStableNormalizedLogarithmicSpecialDivisorComparison_of_original :
    let _ := totalReduced F
    let _ := totalNoetherian F
    ∀ j : Fin (n + 1), comparisonAt F e j := by
  let _ := totalReduced F
  let _ := totalNoetherian F
  change ∀ j : Fin (n + 1), comparisonAt F e j
  intro j
  let _ := actualNormalizedComponent_isSeparated (q F) e j (hN F)
  let A := actualNormalizedComponentCanonicalModuleFrame (q F) e j (hN F)
  let P := actualCanonicalModuleAtlasLine A
  let I := actualStableMarkingDivisorIdeal F
  let J := I.comap (v F e j)
  let d := actualNormalizedComponentConductorι (q F) e j
  let s := actualNormalizedComponentSpecialDivisorι (q F) e F.prestable.marks j
    F.prestable.section_eq
  have hD : topologicalKrullDim (X F) ≤ 1 := (actualStableGeometricFamily_dimension F).le
  let a := actualStableNormalizedLogarithmic_markedConductorIso F e j
  let b := (Scheme.Modules.pullbackCongr (componentMap_eq F e j).symm).app
      (actualStableMarkingIdealModule F) ≪≫
    actualStableNormalizedMarkingIdeal_pullbackIso F e j (hN F) hD
  have hProduct : s.ker = J.subschemeι.ker * d.ker := by
    rw [J.ker_subschemeι, mul_comm]
    exact actualStableNormalizedSpecialDivisor_ideal_eq_conductor_mul_marking F e j (hN F)
  have hCartier (x : N F e j) : ∃ (U : (N F e j).affineOpens) (r : Γ(N F e j, U.val)),
      x ∈ U.val ∧ J.subschemeι.ker.ideal U = Ideal.span {r} ∧
        r ∈ nonZeroDivisorsRight Γ(N F e j, U.val) := by
    rw [J.ker_subschemeι]
    exact actualStableNormalizedMarkingIdeal_effectiveCartier F e j (hN F) hD x
  let c := actualClosedIdealProductHomSheafIso J.subschemeι d s hProduct P hCartier
  exact a ≪≫ homIso (N F e j) b (Iso.refl _) ≪≫ c.symm

end WP.AlgebraicGeometry.MarkedCurves
