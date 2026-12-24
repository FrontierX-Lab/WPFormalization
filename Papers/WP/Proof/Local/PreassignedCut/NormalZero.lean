import Papers.WP.Proof.Local.PreassignedCut.NativeZero
import Papers.WP.Proof.Local.PreassignedCut.AssignedFactory
import Papers.WP.Proof.Local.ActualSignedFibre.Conjugacy

/-! Universal cutoff on the CURRENT preassigned realization. The first
factory, same image and group conjugacy are outputs of the actual cut proof. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.PreassignedCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Local.WordLines WP.V5.Local.JointSupport WP.V5.Local.FrameConjugacy
open WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor WP.V5.SupportCreator
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Local.CoreSL
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

/-- Outside one ORIGINAL physical edge budget, every NN fibre and every
signed frame value on this SAME actual root vanish. This proves signed
absolute integrability, without a finite-total-mass native-cover assumption.
No alternate record, same-Y premise, first-core premise or physical box is
inserted into the public inputs. -/
theorem preassigned_star_zero
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) {g n r : ℕ}
    (o : T.Orbit g n r) (X : G.Moduli g n (fun _=>0))
    (kappa : Fin r→H.Primitive g n X) (hkappa : T.orbitMem o X kappa)
    (C : CutComponentRealization A T o X kappa hkappa) (c : Fin (T.cut o).components)
    (CD : IntrinsicRegionData (A.model g n X) (C.piece c))
    (hStar : ∀e,∃b:Fin 2,(T.cut o).edgeVertex (e,b)=c)
    (h : DeckRegularity (A.model g n X).surface)
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (aC : PSL2) (hpC : ∀v∈(C.piece c).model.surface.domain,
      (C.piece c).point ((C.piece c).model.surface.project v)=
        (A.model g n X).surface.project (aC • v))
    (Gamma : CoreGroup) (coreC : CoreCoordinateRealization (C.piece c).model.surface Gamma.val)
    (R0 : ℝ) (hR : 0≤R0) (j : ℕ)
    (hbad : ∃e,4*R0*(2*(j:ℝ)+(2*(j:ℝ))^2)<H.length (kappa e)) :
    (∀f:(Fin j→PSL2)→ℝ≥0∞,Measurable f→actualFibre R0 j f Gamma=0) ∧
    (∀f:(Fin j→PSL2)→ℝ,
      (∀fr,signedFrameValue Gamma R0 j f fr=0) ∧
      Integrable (signedFrameValue Gamma R0 j f) (frameMeasure Gamma.val) ∧
      signedFibre Gamma R0 j f=0) := by
  let B:=A.model g n X
  let hc:=AC.complete_domain g n X
  let : DiscreteTopology l.group:=source_lift_discrete B.surface l
  let : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
  let F:=cutClasses B.surface hc B.curves l (physicalCut A X kappa)
  let hs:=WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hc B.curves l
    (physicalCut A X kappa) (physicalCut_simple A T AC o X kappa hkappa)
  let hd:=WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hc B.curves l
    (physicalCut A X kappa) (physicalCut_disjoint A T AC o X kappa hkappa)
  let HF:=source_lift_finite_area B.surface hc l
  obtain ⟨z,hz,hS,hCore,hY,d,hdG⟩:=preassigned_native_factory A T AC o X kappa hkappa l h C c aC hpC Gamma coreC
  let S:=finiteCutQuotientSurface l.group HF F hs hd z hz
  let hi:=pieceDomain_interior_nonempty l.group F z hz
  let Gamma0:=sourceCoreGroup S hS hCore hi
  have hNo : ¬BoundedSupportImage B hc h l R0 j (sourceImage B hc l F z) := by
    intro hb
    rw [hY] at hb
    obtain ⟨e,he⟩:=hbad
    exact (not_lt_of_ge (preassigned_edge_le_of_bounded_image A T AC o X kappa hkappa C c CD
      hStar h l R0 j hb e)) he
  constructor
  · intro f hf
    exact (actualFibre_conjugacy R0 j f hf Gamma0 Gamma d hdG).symm.trans
      (native_actualFibre_zero B hc h l F hs hd z hz hS hCore R0 hR j hNo f hf)
  · intro f
    have hzero : ∀fr,signedFrameValue Gamma R0 j f fr=0 := by
      intro fr
      let e:=actualFrameEquiv Gamma0.val Gamma.val d hdG
      have he:=signedFrameValue_conjugacy Gamma0 Gamma d hdG R0 j f (e.symm fr)
      change signedFrameValue Gamma R0 j f (e (e.symm fr))=_ at he
      rw [e.apply_symm_apply] at he
      exact he.trans (native_signedFrameValue_zero B hc h l F hs hd z hz hS hCore R0 hR j hNo f _)
    refine ⟨hzero,?_,?_⟩
    · have he : signedFrameValue Gamma R0 j f=fun _=>0:=funext hzero
      rw [he]
      exact integrable_zero _ _ _
    · unfold signedFibre
      simp_rw [hzero]
      exact integral_zero _ _
end WP.V5.PreassignedCut
