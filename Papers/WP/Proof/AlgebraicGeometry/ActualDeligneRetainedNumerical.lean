import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneExceptionalNotWhole
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedPowerDual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedMarksDiagonal

/-! Deletion of one mark can leave a single exceptional component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.AlgebraicGeometry.CurveGenus

local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {g m n : ℕ} (F : StableMarkedCurveFamily (pt K) g (m + 1))
    (e : Fin (n + 1) ≃ IrreducibleComponent F.prestable.curve) (k : Fin (m + 1))

variable [IsProper F.prestable.projection] [IsReduced F.prestable.curve]
    [IsNoetherian F.prestable.curve] [ConnectedSpace F.prestable.curve]

open PrestableLog

abbrev omitMark := actualPrestableSelectedMarks k.succAboveEmb F

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2400000 in
-- Calculate the actual unit isomorphism on the exceptional component.
theorem retained_components
    [Finite (MarkedFamilyIso F.prestable.projection F.prestable.projection
      F.prestable.marks F.prestable.marks)]
    (hr : 2 < 2 * g + m) (hN : AtWorstNodal F.prestable.projection)
    (hD : topologicalKrullDim F.prestable.curve ≤ 1)
    (hg : Module.finrank K (nativeStructureCohomology F.prestable.projection 1) = g) :
    PositiveExceptOne F.prestable.projection e (canonicalLogarithmicLine (omitMark F k)) := by
  let R := omitMark F k
  let L := canonicalLogarithmicLine R
  let q := F.prestable.projection
  let N (j : Fin (n + 1)) :=
    actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
  let ν (j : Fin (n + 1)) :=
    actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
      actualReducedCurveComponentι (e j)
  have test (j : Fin (n + 1)) :
      PositiveAt q e L j ∨
        (ActualForgetOneExceptional F e k j ∧
          Nonempty ((Scheme.Modules.pullback (ν j)).obj L ≅ unit (N j))) := by
    let _ := actualNormalizedComponent_isSeparated q e j hN
    let v := actualNormalizationComponentι_comp_normalization q e j
    let E := (Scheme.Modules.pullbackCongr v.symm).app L ≪≫
      normalizedLogarithmicSpecialDivisorComparison_of_original R e j
    rcases actualForgetOne_normalizedDegree_or_trivalentWithMark F.prestable.projection e j
        F.prestable.marks k F.prestable.section_eq hN hD (actualStableFieldMark_smoothAt F k)
        hr hg with h|h
    · obtain ⟨w⟩ := positive_zero q e R.marks j R.section_eq hN hD h
      refine Or.inl ⟨⟨w.point,w.point_over,w.value ≫ E.inv,?_,?_⟩⟩
      · intro he
        apply w.value_ne_zero
        apply (cancel_mono E.inv).mp
        exact he.trans zero_comp.symm
      rw [Functor.map_comp, w.value_pullback_zero, zero_comp]
    obtain ⟨T⟩ := two_point_unit q e R.marks j R.section_eq hN hD h.1 h.2.1
    exact Or.inr ⟨h,⟨E ≪≫ T⟩⟩
  by_cases hp : ∀ j, PositiveAt q e L j
  · exact Or.inl hp
  obtain ⟨j,hj⟩ := not_forall.mp hp
  obtain ⟨h,hT⟩ := (test j).resolve_left hj
  obtain ⟨l,hl⟩ := other_component F e k hr hN hD hg
  have hne : l ≠ j := fun he => hl (he.symm ▸ h)
  have hn : 0 < n := by
    by_contra hzero
    exact hne (Fin.ext (by have h₁ := l.isLt; have h₂ := j.isLt; omega))
  refine Or.inr ⟨hn,j,hT,?_⟩
  intro i hi
  exact (test i).resolve_right fun ha => hi
    (actualStableFieldMark_unique_component F e k ha.1.2.2.2 h.2.2.2)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
