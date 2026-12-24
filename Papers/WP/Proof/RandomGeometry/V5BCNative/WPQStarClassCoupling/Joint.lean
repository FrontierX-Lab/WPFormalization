import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.RootReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteWPAreaLaw.MarkedLaw

/-! Actual pair of class readouts of the SAME retained raw coupling sample.
A single Dirac pair on genuine support, zero at cemetery/invalid samples;
no independent geometric law or desired coupling is a field. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped ENNReal
attribute [local instance] Sum.instMeasurableSpace
namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open MeasureTheory Set Common VertexRoot StarFactor PhysicalLabelCutoff RootPrefixGeometry RootPrefixGluing
open FiniteUniformRootMark FiniteMarkedBorel FiniteWPAreaLaw InfiniteAreaClassLaw QInfiniteRealization
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Statements WP.V5.MeasuredGeometry

abbrev LiveJoined := CodeForestTip × CompleteDecoration × Spine (Real.pi/2)
abbrev CemeteryJoined := CodeForestTip × Unit × Spine (Real.pi/2)

local instance cemeteryJoined_measurableSpace : MeasurableSpace CemeteryJoined :=
  inferInstanceAs (MeasurableSpace (CodeForestTip × Unit × Spine (Real.pi/2)))
local instance liveJoined_measurableSpace : MeasurableSpace LiveJoined :=
  inferInstanceAs (MeasurableSpace (CodeForestTip × CompleteDecoration × Spine (Real.pi/2)))
local instance splitJoined_measurableSpace : MeasurableSpace (CemeteryJoined ⊕ LiveJoined) :=
  Sum.instMeasurableSpace
local instance splitMiddle_measurableSpace :
    MeasurableSpace ((Unit × Spine (Real.pi/2)) ⊕ (CompleteDecoration × Spine (Real.pi/2))) :=
  Sum.instMeasurableSpace

def splitJoined : CodeJoined ≃ᵐ CemeteryJoined ⊕ LiveJoined := by
  let e : (CodeForestTip × ((Unit ⊕ CompleteDecoration) × Spine (Real.pi/2))) ≃ᵐ
      CemeteryJoined ⊕ LiveJoined :=
    ((MeasurableEquiv.refl CodeForestTip).prodCongr
      (MeasurableEquiv.sumProdDistrib Unit CompleteDecoration (Spine (Real.pi/2)))).trans
        (MeasurableEquiv.prodSumDistrib CodeForestTip (Unit × Spine (Real.pi/2))
          (CompleteDecoration × Spine (Real.pi/2)))
  exact e

def LiveSupport (p : LiveJoined) : Prop :=
  StrictAdmissible 0 (forgetMark p.1.1.1).1 (forgetMark p.1.1.1).2 ∧
    SeedSupport (attachSource p.2.1 p.2.2)

theorem measurableSet_liveSupport : MeasurableSet {p | LiveSupport p} :=
  (measurableSet_strictMarkedCode.preimage measurable_fst.fst.fst).inter
    (measurableSet_seedSupport.preimage (measurable_attachSource.comp measurable_snd))

def livePairClass (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (R : SupportedRealizations) (p : {p : LiveJoined // LiveSupport p}) : ProperGHP × ProperGHP :=
  (finiteMarkedClass C F ⟨p.val.1.1.1,p.property.1⟩,
    supportedGraftClass R ⟨attachSource p.val.2.1 p.val.2.2,p.property.2⟩)

@[fun_prop] theorem measurable_livePairClass (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (R : SupportedRealizations) :
    Measurable (livePairClass C F R) :=
  ((measurable_finiteMarkedClass C F).comp
    ((measurable_fst.fst.fst.comp measurable_subtype_coe).subtype_mk)).prodMk
      ((measurable_supportedGraftClass C R).comp
        ((measurable_attachSource.comp (measurable_snd.comp measurable_subtype_coe)).subtype_mk))

def livePairKernel (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (R : SupportedRealizations) (p : LiveJoined) : Measure (ProperGHP × ProperGHP) := by
  classical
  exact if h : LiveSupport p then Measure.dirac (livePairClass C F R ⟨p,h⟩) else 0

@[fun_prop] theorem measurable_livePairKernel (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (R : SupportedRealizations) :
    Measurable (livePairKernel C F R) := by
  classical
  exact Measurable.dite (Measure.measurable_dirac.comp (measurable_livePairClass C F R))
    measurable_const measurableSet_liveSupport

def jointClassKernel (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (R : SupportedRealizations) (p : CodeJoined) : Measure (ProperGHP × ProperGHP) :=
  Sum.elim (fun _ : CemeteryJoined => 0) (livePairKernel C F R) (splitJoined p)

@[fun_prop] theorem measurable_jointClassKernel (C : QuotientClassicalGeometry)
    (F : ClassicalFiniteGeometrySource) (R : SupportedRealizations) :
    Measurable (jointClassKernel C F R) :=
  (measurable_const.sumElim (measurable_livePairKernel C F R)).comp splitJoined.measurable

theorem jointClassKernel_live (C : QuotientClassicalGeometry) (F : ClassicalFiniteGeometrySource)
    (R : SupportedRealizations) (a : CodeForestTip) (d : CompleteDecoration)
    (w : Spine (Real.pi/2))
    (hq : StrictAdmissible 0 (forgetMark a.1.1).1 (forgetMark a.1.1).2)
    (hd : SeedSupport (attachSource d w)) :
    jointClassKernel C F R (a,(Sum.inr d,w))=
      Measure.dirac (finiteMarkedClass C F ⟨a.1.1,hq⟩,
        supportedGraftClass R ⟨attachSource d w,hd⟩) := by
  classical
  change livePairKernel C F R (a,d,w)=_
  rw [livePairKernel,dite_eq_left (show LiveSupport (a,d,w) from ⟨hq,hd⟩)]
  rfl

end WP.V5.Brownian.BC.WPQStarClassCoupling
