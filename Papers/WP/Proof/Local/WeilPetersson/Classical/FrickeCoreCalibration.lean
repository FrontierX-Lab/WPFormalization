import Papers.WP.Proof.Local.WeilPetersson.ActualLabelledFrickeCoreBoundary
import Papers.WP.Proof.Geometry.CofiniteDeckNoncyclic
import Papers.WP.Proof.External.FiniteAreaFuchsianFiniteGeneration
import Papers.WP.Proof.Local.WeilPetersson.FrickeCoreCalibrationTargets

/-! Finite generation of the reference pants surface and the area and
physical boundary calibration of the convex core of a marked Fricke representation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical
universe u v w
namespace WP.V5.Local.WeilPetersson.Classical
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.CoreMarking WP.V5.Stage1

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {g n : ℕ} {hs : WP.Stable g n} (S : ClassicalWPTypeSource B g n hs)

/-- The SAME actual reference pants source is finitely generated and
noncyclic. Root-approved derived ordinary geometry; exact original target,
not an assumption about an arbitrary reference with only numeric genus. -/
theorem reference_pants_finite_type :
    S.reference.val.val.group.FG ∧ ¬IsCyclic (Deck S.reference.val) := by
  exact ⟨WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG.finite_area_finitelyGenerated
    S.reference.val S.reference.property.2,
    WP.V5.Local.Representation.deck_not_isCyclic_of_finite_area S.reference.val S.reference.property.2⟩

local instance (Gamma : SurfaceGroup) : IsCancelSMul Gamma.val.group ℍ :=
  UniformPrimitiveProof.free_psl_of_discrete_torsionFree Gamma.val.group Gamma.property.2

/-- For each original mixed Fricke representation and coherent lift, the physical
convex core has the reference area. The positive labels enumerate all boundary
components and preserve the periods and unoriented peripheral conjugacy classes. -/
theorem labelled_fricke_core_metric :
  ∀ (L : Fin n → ℝ) (rho : BorderedWP.MarkedRepresentation S.referencePeripheral L),
    let Gamma:=BorderedWP.markedImage rho
    ∃ (hfg : Gamma.val.group.FG) (hnc : ¬IsCyclic (Deck Gamma)),
      ∀ l : SL2Lift Gamma.val.group,
        ((FGCore.coreSurface Gamma.val.group l hfg hnc).area univ).toReal=
          2*Real.pi*(2*(g : ℝ)+(n : ℝ)-2) ∧
        ∃ (beta : BoundarySystem Gamma (Fintype.card {i : Fin n // 0<L i}))
          (label : {i : Fin n // 0<L i} ≃ Fin (Fintype.card {i : Fin n // 0<L i})),
          ∀ i : {i : Fin n // 0<L i},
            beta.lengths (label i)=L i.val ∧
            ∃ b : Deck Gamma,
              ((beta.axis (label i)).deck : PSL2)=
                (b : PSL2)*rho.val.hom (S.referencePeripheral.generator i.val)*(b : PSL2)⁻¹ ∨
              ((beta.axis (label i)).deck : PSL2)=
                (b : PSL2)*(rho.val.hom (S.referencePeripheral.generator i.val))⁻¹*(b : PSL2)⁻¹ := by
  intro L rho
  obtain ⟨href,hnc⟩ := reference_pants_finite_type S
  let hfg := WP.V5.SignedWPPointGap.markedImage_fg_of_reference S.referencePeripheral L rho href
  let hNon := WP.V5.SignedWPPointGap.markedImage_noncyclic_of_reference
    S.referencePeripheral L rho hnc
  refine ⟨hfg,hNon,fun l => ?_⟩
  exact ⟨actual_labelled_fricke_core_area S L rho hfg hNon l,
    actual_labelled_fricke_core_boundary S L rho hfg hNon l⟩
end WP.V5.Local.WeilPetersson.Classical
