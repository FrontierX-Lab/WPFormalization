import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableLogarithmicNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicDenseCanonicalInclusion
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSectionProjSurjective
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLineMapDetection

/-! The canonical module embeds into the logarithmic twist on the dense unmarked open. -/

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


open PrestableLog Scheme.IdealSheafData
variable {S : Scheme.{0}} {g n : ℕ}
    (F : PointedPrestableFamily S g n) (M : F.curve.Modules)

private theorem dense_product (J : Finset (Fin n)) :
    Dense ((∏ i ∈ J, (F.marks i).ker).support : Set F.curve)ᶜ := by
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    change Dense (∅ : Set F.curve)ᶜ
    rw [Set.compl_empty]
    exact dense_univ
  | insert i J hi ih =>
    let _ := F.proper
    let _ := F.connected
    let _ : IsClosedImmersion (F.marks i) := by
      have _ : IsClosedImmersion (F.marks i ≫ F.projection) := by
        rw [F.section_eq]
        infer_instance
      exact IsClosedImmersion.of_comp _ F.projection
    have h := actualCurveSection_offSupport_dense F.projection (F.marks i)
      (F.section_eq i) (fun y =>
        (F.geometricFibres (S.residueField y) (S.fromSpecResidueField y)).dimension)
    rw [Finset.prod_insert hi, support_mul]
    change Dense ((↑(F.marks i).ker.support ∪ _)ᶜ : Set F.curve)
    rw [Set.compl_union]
    exact h.inter_of_isOpen_left ih (F.marks i).ker.support.2.isOpen_compl

def includeLog : M ⟶ markedLogarithmicTwist F M :=
  (homUnitIso F.curve M).inv ≫ mapHom F.curve (unit F.curve) M
    (inclusion (markingDivisorIdeal F).subschemeι) (𝟙 M)

theorem includeLog_dense :
    ∃ U : F.curve.Opens, Dense (U : Set F.curve) ∧
      IsIso ((Scheme.Modules.pullback U.ι).map (includeLog F M)) := by
  let D := markingDivisorIdeal F
  let U : F.curve.Opens := ⟨(D.support : Set F.curve)ᶜ,D.support.2.isOpen_compl⟩
  let P := Scheme.Modules.pullback U.ι
  let I := markingIdealModule F
  let a := inclusion D.subschemeι
  have h : Disjoint (Set.range U.ι) (Set.range D.subschemeι) := by
    rw [Scheme.Opens.range_ι, range_subschemeι]
    exact disjoint_compl_left
  let c := comparison U.ι I M
  let b := comparison U.ι (unit F.curve) M
  let _ : IsIso c := markedLogarithmicTwist_homComparison_isIso F U.ι M
  let _ : IsIso (P.map a) := actualSectionIdeal_pullbackInclusion_off_range_isIso _ _ h
  let _ : IsIso b := comparison_unit_isIso U.ι M
  have he : IsIso (P.map (includeLog F M) ≫ c) := by
    unfold includeLog c
    rw [Functor.map_comp, Category.assoc, comparison_naturality U.ι (unit F.curve) M, P.map_id]
    change IsIso (_ ≫ b ≫ (homIso U.toScheme (asIso (P.map a)).symm (Iso.refl _)).hom)
    infer_instance
  exact ⟨U,dense_product F Finset.univ,IsIso.of_isIso_comp_right _ c⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
