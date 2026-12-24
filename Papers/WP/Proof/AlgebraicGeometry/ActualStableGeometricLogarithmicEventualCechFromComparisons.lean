import Papers.WP.Proof.AlgebraicGeometry.ActualStableGeometricLogarithmicEventualCechFromConductor
import Papers.WP.Proof.AlgebraicGeometry.ActualStableGeometricLogarithmicCoverFromComparison

/-! The actual stable geometry reduces all sufficiently large positive
ordered Čech groups to the two literal normalized line comparisons. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {g m : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g m)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection

local instance stableGeometricComparisonsProper : IsProper (q F) := F.prestable.proper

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
  (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(X F, O F A i ⊓ O F A j) :=
  actualOpenFrameTransition (O F A) A.frame i j
private abbrev Power (d : ℕ) := actualZariskiGluedLine (O F A) (fun i j => u F A i j ^ d)
private abbrev hN := actualStableGeometricFamily_atWorstNodal F
private abbrev N (j : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev ν (j : Fin (n + 1)) [IsReduced (X F)] [IsNoetherian (X F)] :=
  actualNormalizationComponentι (q F) e j ≫ (actualGenericStalkCoproductMap (X F)).fromNormalization
private abbrev δ (j : Fin (n + 1)) [IsReduced (X F)] [IsNoetherian (X F)] :=
  actualNormalizedComponentSpecialDivisorι (q F) e F.prestable.marks j F.prestable.section_eq

/-- The original normalized logarithmic line is compared with its
true branch-and-mark divisor twist on every normalized component. -/
abbrev ActualStableNormalizedLogarithmicSpecialDivisorComparison :=
  let _ := totalReduced F
  let _ := totalNoetherian F
  ∀ j : Fin (n + 1),
    let _ := actualNormalizedComponent_isSeparated (q F) e j (hN F)
    let C := actualNormalizedComponentCanonicalModuleFrame (q F) e j (hN F)
    (Scheme.Modules.pullback (ν F e j)).obj
      (actualStableCanonicalLogarithmicLine_arbitraryBase F) ≅
      homSheaf (N F e j) (ideal (δ F e j)) (actualCanonicalModuleAtlasLine C)

/-- The two true original normalized canonical and logarithmic
comparisons suffice for eventual geometric positive Čech exactness. -/
theorem exists_actualStableGeometricLogarithmicOrderedCech_positiveExact_of_normalizedComparisons
    (hRange : 2 < 2 * g + m)
    (hCanonical : ActualStableNormalizedCanonicalConductorComparison F e)
    (hLog : ActualStableNormalizedLogarithmicSpecialDivisorComparison F e) :
    ∃ m : ℕ, ∀ d : ℕ, m ≤ d →
      actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
        ((affineGroundModuleSheafFunctor (q F)).obj (Power F A d)) (O F A)) :=
  exists_actualStableGeometricLogarithmicOrderedCech_positiveExact_of_conductorComparison
    F e A hCanonical
    (actualStableGeometricLogarithmic_hasNormalizedZeroSections_of_comparisons F e hRange hLog)

end WP.AlgebraicGeometry.MarkedCurves
