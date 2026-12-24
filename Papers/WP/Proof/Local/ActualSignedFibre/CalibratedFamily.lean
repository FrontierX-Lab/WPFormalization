import Papers.WP.Proof.Local.WeilPetersson.Classical.FrickeCoreCalibration
import Papers.WP.Proof.Local.BoundaryPerimeter.Consumer
import Papers.WP.Proof.Local.ActualSignedFibre.Frame

/-! Bounded OWN actual-representation family consumer. Classical leaves
supply only the approved reference/core calibration. Actual catalogue matching
and the existing intrinsic bound supply the estimate on the SAME signed
primitive-tuple frame integral. No WP integrability or law is asserted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
universe u v w
namespace WP.V5.CalibratedFamily
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.CoreMarking
open WP.V5.Local.WordLines WP.V5.Local.JointSupport WP.V5.Local.SupportConjugation
open WP.V5.Local.CarrierIntegrability WP.V5.Local.FGIntrinsicFiber WP.V5.Local.TupleIntegral
open WP.V5.ActualCutFibres WP.V5.ActualSignedFibre WP.V5.Stage1

local instance (Gamma : SurfaceGroup) : IsCancelSMul Gamma.val.group ℍ :=
  UniformPrimitiveProof.free_psl_of_discrete_torsionFree Gamma.val.group Gamma.property.2

/-- The canonical native core's actual source group is precisely the SAME
Gamma, including its literal core. Only proof fields are ignored by subtype
extensionality, never geometric data or a fibre equality. -/
theorem canonical_source_core_eq (Gamma : CoreGroup) (l : SL2Lift Gamma.val.val.group)
    (hfg : Gamma.val.val.group.FG) (hnc : ¬IsCyclic Gamma.val.val.group) :
    sourceCoreGroup (FGCore.coreSurface Gamma.val.val.group l hfg hnc)
      (finitely_generated_core_regularity Gamma.val l hfg hnc)
      (finitely_generated_core_domain_source Gamma.val l hfg hnc)
      (by exact Gamma.property)=Gamma := by
  apply Subtype.ext
  apply Subtype.ext
  apply congrArg SubgroupState.mk
  apply ClosedSubgroup.ext
  apply Set.ext
  intro a
  change a∈sourceDeck (FGCore.coreSurface Gamma.val.val.group l hfg hnc) ↔ a∈Gamma.val.val.group
  rw [finitely_generated_core_sourceDeck Gamma.val l hfg hnc]

/-- Exact SAME-group/source signed integral, with the existing actual
unnormalized frameMeasure and literal full-support predicate. -/
theorem signedFibre_eq_canonical_native (Gamma : CoreGroup) (l : SL2Lift Gamma.val.val.group)
    (hfg : Gamma.val.val.group.FG) (hnc : ¬IsCyclic Gamma.val.val.group)
    (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ) :
    signedFibre Gamma R j f=
      ∫ fr, signedQuotientTupleSum Gamma.val R j
        (relativeCoreSubset (FGCore.coreSurface Gamma.val.val.group l hfg hnc) Gamma.val j)
        (relativeCoreSubset_invariant (FGCore.coreSurface Gamma.val.val.group l hfg hnc)
          (finitely_generated_core_regularity Gamma.val l hfg hnc)
          (finitely_generated_core_domain_source Gamma.val l hfg hnc) Gamma.val
          (finitely_generated_core_sourceDeck Gamma.val l hfg hnc) j) f fr ∂frameMeasure Gamma.val := by
  let N:=FGCore.coreSurface Gamma.val.val.group l hfg hnc
  let hN:=finitely_generated_core_regularity Gamma.val l hfg hnc
  let hCore:=finitely_generated_core_domain_source Gamma.val l hfg hnc
  have he:=signedFibre_eq_source_integral N hN hCore (by exact Gamma.property) R j f
  have hc:=canonical_source_core_eq Gamma l hfg hnc
  have hg : sourceGroup N hN=Gamma.val := congrArg Subtype.val hc
  rw [hc] at he
  let J := fun d : {Delta : SurfaceGroup // sourceDeck N=Delta.val.group} =>
    ∫ fr, signedQuotientTupleSum d.val R j (relativeCoreSubset N d.val j)
      (relativeCoreSubset_invariant N hN hCore d.val d.property j) f fr ∂frameMeasure d.val
  have hp : (⟨sourceGroup N hN,rfl⟩ : {Delta : SurfaceGroup // sourceDeck N=Delta.val.group})=
      ⟨Gamma.val,finitely_generated_core_sourceDeck Gamma.val l hfg hnc⟩ := Subtype.ext hg
  have heJ : signedFibre Gamma R j f=J ⟨sourceGroup N hN,rfl⟩ := he
  exact heJ.trans (congrArg J hp)

/-- One M_R is fixed BEFORE every normal source/type, physical L, actual
rho, order and bounded Borel source-window test. The source's exact area and
period normalization enter through the TWO approved ordinary scopes, while
this estimate and its same-object/cross-catalogue substitutions are OWN
proofs. No desired estimate or integrability conclusion is a premise. -/
theorem uniform_actual_representation_family_bound (R : ℝ) (hR : 0≤R) :
    ∃ M : ℕ, ∀ (Ppsi : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} Ppsi)
      (H : HyperbolicCurveGeometry.{u,v,w} G) (A : AmbientRealization H)
      (hc : CompleteAmbient A) (B : SourceBundle A hc)
      (g n : ℕ) (hs : WP.Stable g n) (S : ClassicalWPTypeSource B g n hs)
      (L : Fin n→ℝ) (rho : BorderedWP.MarkedRepresentation S.referencePeripheral L)
      (j : ℕ) (f : WindowTuple R j→ℝ), Measurable f →
      ∀ K : ℝ, 0≤K → (∀ a, |f a|≤K) →
      |signedFibre (representedCoreGroup S.referencePeripheral L rho) R j (extendWindowTest f)|≤
        (M : ℝ)^j*K*(2*Real.pi*(2*(g : ℝ)+(n : ℝ)-2)+
          (∑ i : Fin n, L i)*Real.sinh (R/2)) := by
  obtain ⟨M,hM⟩ := WP.V5.BoundaryPerimeter.uniform_fg_bound_any_catalogue R hR
  refine ⟨M,?_⟩
  intro Ppsi G H A hc B g n hs S L rho j f hf K hK hfK
  let Gamma:=representedCoreGroup S.referencePeripheral L rho
  obtain ⟨hfg,hnc,hcal⟩ := WP.V5.Local.WeilPetersson.Classical.labelled_fricke_core_metric S L rho
  let l:=CoherentLift.classicalLift Gamma.val.val.group Gamma.val.property.2
  obtain ⟨harea,beta,label,hslots⟩ := hcal l
  have hfgG : Gamma.val.val.group.FG := hfg
  have hncG : ¬IsCyclic Gamma.val.val.group := hnc
  have hareaG : ((FGCore.coreSurface Gamma.val.val.group l hfgG hncG).area univ).toReal=
      2*Real.pi*(2*(g : ℝ)+(n : ℝ)-2) := harea
  have hper : (∑ i, beta.lengths i)=∑ i : Fin n, L i :=
    WP.V5.SignedWPPointGap.perimeter_eq_of_labelled_lengths Gamma.val L rho.property.nonnegative
      beta label (fun i => (hslots i).1)
  let betaG : BoundarySystem Gamma.val (Fintype.card {i : Fin n // 0<L i}) := beta
  have hperG : (∑ i, betaG.lengths i)=∑ i : Fin n, L i := hper
  have hb:=hM Gamma.val l hfgG hncG _ betaG j (extendWindowTest f)
    (measurable_extendWindowTest f hf) K (fun a => by
      simpa only [Real.norm_eq_abs] using extendWindowTest_bound f K hK
        (fun t => by simpa only [Real.norm_eq_abs] using hfK t) a)
  rw [←signedFibre_eq_canonical_native Gamma l hfgG hncG R j (extendWindowTest f),hareaG,hperG] at hb
  exact hb
end WP.V5.CalibratedFamily
