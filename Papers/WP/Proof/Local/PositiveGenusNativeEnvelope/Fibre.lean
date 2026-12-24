import Papers.WP.Proof.Local.PositiveGenusNativeEnvelope.Geometry
import Papers.WP.Proof.Local.BoundedCarrierCodes.Physical
import Papers.WP.Proof.Local.IntrinsicFiber.Nonnegative

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Local.PositiveEnvelope
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.PositiveStarCount
open WP.V5.Local.WordLines WP.V5.Local.JointSupport WP.V5.Local.CoreMarking
open WP.V5.Local.IntrinsicFiber WP.V5.Local.FixedTuple WP.V5.Local.SupportConjugation
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.V5.CutCoreDictionary
open WP.V5.ActualCutFibre WP.V5.ActualSupportFunctor
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

/-- Pure dependent transport retains every physical boundary period. -/
theorem boundary_sum_transport {Gamma Delta : SurfaceGroup} (he : Gamma=Delta)
    {k : ℕ} (b : BoundarySystem Delta k) :
    (∑i,(he.symm ▸ b).lengths i)=∑i,b.lengths i := by
  subst Delta
  rfl

/-- One native packing constant precedes every actual source, complete
record and test. The estimate uses the finite intrinsic core area, never
area of the potentially infinite complete cover. -/
theorem uniform_actual_record_fibre_envelope (R : ℝ) (hR : 0≤R) :
    ∃ M_R : ℕ,∀(B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
      (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
      (n : ℕ) (beta : Fin n≃ParabolicCuspClass l.group) (q : StarRecord B hc l beta)
      (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞),Measurable f→∀C : ℝ≥0∞,(∀a,f a≤C)→
      starFibre B hc l beta h R j f q≤(M_R:ℝ≥0∞)^j*C*
        ((recordSurface B hc l q.catalogue q.simple q.disjoint beta q.root).area univ+
          ENNReal.ofReal ((∑i,sourceBoundaryPeriods B hc l (nativeEdges B hc l q.catalogue)
            (nativeEdges_injective B hc l q.catalogue)
            (nativeEdges_simple B hc l q.catalogue q.simple)
            (nativeEdges_disjoint B hc l q.catalogue q.disjoint) beta q.root i)*Real.sinh (R/2))) := by
  obtain ⟨M_R,hM⟩:=uniform_native_intrinsic_fiber_bound R hR
  refine ⟨M_R,?_⟩
  intro B hc h l n beta q j f hf C hfC
  let :=source_lift_discrete B.surface l
  let :=source_lift_free B.surface l
  let kp:=nativeEdges B hc l q.catalogue
  let ki:=nativeEdges_injective B hc l q.catalogue
  let ks:=nativeEdges_simple B hc l q.catalogue q.simple
  let kd:=nativeEdges_disjoint B hc l q.catalogue q.disjoint
  let F:=MarkedCut.orderedCut l.group kp
  let fs:=MarkedCut.orderedCut_simple l.group kp ks
  let fd:=MarkedCut.orderedCut_disjoint l.group kp kd
  let HF:=source_lift_finite_area B.surface hc l
  let z:=componentPoint B hc l kp ki ks kd beta q.root
  have hz:z∈cutOpen l.group F:=GlobalFactory.lift_mem l.group F _
  let N:=componentNativeSurface B hc l kp ki ks kd beta q.root
  let HN:=actual_regularity (sourceGroup B.surface h) l F z HF fs fd hz
  let HC:=nativeCut_source_core B hc h l F fs fd z hz
  let HI:=pieceDomain_interior_nonempty l.group F z hz
  have hGamma:sourceGroup N HN=componentGroup B hc h l kp ki ks kd beta q.root:=by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    apply Set.ext
    intro a
    change a∈sourceDeck N↔a∈(cutSurface (sourceGroup B.surface h) l F z).val.group
    exact nativeCut_sourceDeck B hc h l F fs fd z hz ▸ Iff.rfl
  let bk:BoundarySystem (sourceGroup N HN)
      (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.boundaries:=
    hGamma.symm ▸ componentBoundaries B hc h l kp ki ks kd beta q.root
  have hperiod : (∑i,bk.lengths i)=
      ∑i,sourceBoundaryPeriods B hc l kp ki ks kd beta q.root i := by
    rw [boundary_sum_transport hGamma]
    apply Finset.sum_congr rfl
    intro i _
    exact (component_boundary_periods B hc h l kp ki ks kd beta q.root i).trans
      (slot_period B hc l kp ki ks kd beta q.root i).symm
  have hb:=hM l.group HF F fs fd z hz HN HC (sourceGroup N HN) rfl _ bk j f C hfC
  have he:=supportCoordinateFibre_eq_source_quotient_fibre N HN HC HI R j f hf
  change (∫⁻fr,quotientTupleSum (sourceGroup N HN) R j
      (relativeCoreSubset N (sourceGroup N HN) j)
      (relativeCoreSubset_invariant N HN HC (sourceGroup N HN) rfl j) f fr
        ∂frameMeasure (sourceGroup N HN))≤
      (M_R:ℝ≥0∞)^j*C*(N.area univ+ENNReal.ofReal ((∑i,bk.lengths i)*Real.sinh (R/2))) at hb
  rw [←he,hperiod] at hb
  exact hb

end WP.V5.Local.PositiveEnvelope
