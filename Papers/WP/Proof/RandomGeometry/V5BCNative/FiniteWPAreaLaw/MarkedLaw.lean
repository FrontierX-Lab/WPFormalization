import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteWPAreaLaw.Dictionary
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteWPAreaLaw.MarkedKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftQuotientBallTransfer.Support

/-! SAME original full WP-area class law, now on the actual marked finite
code carrier and its original chain quotient / unrenormalized area. The
published finite WP dictionary remains an explicit normal conditional input. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Brownian.BC.FiniteWPAreaLaw
open MeasureTheory Set Common FiniteUniformRootMark FiniteMarkedBorel
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.Statements WP.V5.Local.AreaRootedClasses WP.V5.MeasuredGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.External.HyperbolicPacking

variable {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
  {H : WP.External.HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A}

theorem marked_mixture_class_law (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (N : ℕ) :
    (markedCodeLaw 0 N).bind (markedClassKernel C F)=
      (fixedSizeTreeMeasure 0 N).bind (finiteKernel C F) := by
  rw [markedCodeLaw,Measure.bind_bind measurable_attachMark.aemeasurable
    (measurable_markedClassKernel C F).aemeasurable]
  congr 1
  funext t
  exact attachMark_class_law C F t

def codeClassKernel (_C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (q : MarkedCode) : Measure ProperGHP := by
  classical
  exact if h : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2 then
    Measure.dirac (toProperGHP (finiteCodeProper F ⟨q,h⟩)) else 0

theorem codeClassKernel_eq (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource) :
    codeClassKernel C F=markedClassKernel C F := by
  classical
  funext q
  unfold codeClassKernel markedClassKernel
  split_ifs with h
  · rw [finiteCodeClass_eq_native]
  · rfl

@[fun_prop] theorem measurable_codeClassKernel (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) : Measurable (codeClassKernel C F) := by
  rw [codeClassKernel_eq]
  exact measurable_markedClassKernel C F

theorem actual_wp_marked_code_class_law (C : QuotientClassicalGeometry)
    {B : SourceBundle A hcomplete} {N : ℕ} {hs : WP.Stable 0 (N+2)}
    {W : ClassicalWPTypeSource B 0 (N+2) hs} {F : ClassicalFiniteGeometrySource}
    (D : ClassicalFiniteWPDictionary B N hs W F) :
    wpGHPLaw C B 0 (N+2) hs=(markedCodeLaw 0 N).bind (codeClassKernel C F) := by
  rw [codeClassKernel_eq,marked_mixture_class_law]
  exact actual_wp_area_class_law C D

/-- Original marked law pulled back to its genuine strict support. -/
def strictMarkedLaw (N : ℕ) : Measure StrictMarkedCode :=
  (markedCodeLaw 0 N).comap Subtype.val

theorem strictMarkedLaw_map_val (N : ℕ) (hN : 0<N) :
    (strictMarkedLaw N).map Subtype.val=markedCodeLaw 0 N := by
  unfold strictMarkedLaw
  have he := map_comap_subtype_coe measurableSet_strictMarkedCode (markedCodeLaw 0 N)
  change ((markedCodeLaw 0 N).comap (Subtype.val : StrictMarkedCode → MarkedCode)).map Subtype.val=_ at he
  rw [he]
  exact Measure.restrict_eq_self_of_ae_mem
    (GraftQuotientBallTransfer.actual_markedCodeLaw_ae_strict 0
      ⟨le_rfl,Real.pi_pos⟩ N hN)

theorem strictMarkedLaw_class (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (N : ℕ) (hN : 0<N) :
    (strictMarkedLaw N).map (fun q => toProperGHP (finiteCodeProper F q))=
      (markedCodeLaw 0 N).bind (codeClassKernel C F) := by
  rw [←strictMarkedLaw_map_val N hN]
  have he : ((strictMarkedLaw N).map (Subtype.val : StrictMarkedCode → MarkedCode)).bind
      (codeClassKernel C F) = (strictMarkedLaw N).bind
        (fun q => codeClassKernel C F q.val) := by
    unfold Measure.bind
    rw [Measure.map_map (measurable_codeClassKernel C F) measurable_subtype_coe]
    rfl
  rw [he]
  have hk : (fun q : StrictMarkedCode => codeClassKernel C F q.val)=
      fun q => Measure.dirac (toProperGHP (finiteCodeProper F q)) := by
    funext q
    exact dite_eq_left q.property
  rw [hk]
  exact (Measure.bind_dirac_eq_map _ (measurable_finiteCodeClass C F)).symm

theorem actual_wp_strict_marked_code_class_law (C : QuotientClassicalGeometry)
    {B : SourceBundle A hcomplete} {N : ℕ} (hN : 0<N) {hs : WP.Stable 0 (N+2)}
    {W : ClassicalWPTypeSource B 0 (N+2) hs} {F : ClassicalFiniteGeometrySource}
    (D : ClassicalFiniteWPDictionary B N hs W F) :
    wpGHPLaw C B 0 (N+2) hs=
      (strictMarkedLaw N).map (fun q => toProperGHP (finiteCodeProper F q)) := by
  rw [strictMarkedLaw_class C F N hN]
  exact actual_wp_marked_code_class_law C D

end WP.V5.Brownian.BC.FiniteWPAreaLaw
