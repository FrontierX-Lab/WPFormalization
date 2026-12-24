import Papers.WP.Proof.Local.ActualWindowRecords.Factorial
import Papers.WP.Proof.Local.ActualSignedFibre.Native

/-! Actual bounded Window tests on every genuine preassigned record have
finite absolute NN fibre, integrable signed frame function and literal NN
parts. True finite-cut boundary data is constructed, not a result premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.SignedRecords
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.JointSupport
open WP.V5.Local.WordLines WP.V5.Local.CoreMarking WP.V5.Local.TupleIntegral
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport
open WP.V5.CutComponentFamily WP.V5.CutCoreDictionary WP.V5.ActualCutFibre
open WP.V5.ActualSupportFunctor WP.V5.ActualSignedFibre
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface)) {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
  (q:StarRecord B hc l beta)
local instance absDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance absFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
local notation "kp"=>nativeEdges B hc l q.catalogue
local notation "ki"=>nativeEdges_injective B hc l q.catalogue
local notation "ks"=>nativeEdges_simple B hc l q.catalogue q.simple
local notation "kd"=>nativeEdges_disjoint B hc l q.catalogue q.disjoint
local notation "F"=>MarkedCut.orderedCut l.group kp
local notation "fs"=>MarkedCut.orderedCut_simple l.group kp ks
local notation "fd"=>MarkedCut.orderedCut_disjoint l.group kp kd
local notation "HF"=>source_lift_finite_area B.surface hc l
local notation "z"=>componentPoint B hc l kp ki ks kd beta q.root
local notation "hz"=>GlobalFactory.lift_mem l.group F _
local notation "N"=>componentNativeSurface B hc l kp ki ks kd beta q.root
local notation "HN"=>actual_regularity (sourceGroup B.surface h) l F z HF fs fd hz
local notation "HC"=>nativeCut_source_core B hc h l F fs fd z hz

theorem actual_star_window_parts (R:ℝ) (hR:0≤R) (j:ℕ)
    (f:WindowTuple R j→ℝ) (hf:Measurable f) (C:ℝ) (hC:0≤C) (hfC:∀a,|f a|≤C) :
    actualFibre R j (fun a=>ENNReal.ofReal |extendWindowTest f a|) (starGroup B hc l beta h q)≠⊤ ∧
    Integrable (signedFrameValue (starGroup B hc l beta h q) R j (extendWindowTest f))
      (frameMeasure (starGroup B hc l beta h q).val) ∧
    signedFibre (starGroup B hc l beta h q) R j (extendWindowTest f)=
      (actualFibre R j (fun a=>ENNReal.ofReal (extendWindowTest f a)) (starGroup B hc l beta h q)).toReal-
      (actualFibre R j (fun a=>ENNReal.ofReal (-extendWindowTest f a)) (starGroup B hc l beta h q)).toReal := by
  have hGamma:sourceGroup N HN=componentGroup B hc h l kp ki ks kd beta q.root:=by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    apply Set.ext
    intro a
    change a∈sourceDeck N ↔ a∈(cutSurface (sourceGroup B.surface h) l F z).val.group
    exact nativeCut_sourceDeck B hc h l F fs fd z hz ▸ Iff.rfl
  let bk:BoundarySystem (sourceGroup N HN) (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.boundaries:=
    hGamma.symm ▸ componentBoundaries B hc h l kp ki ks kd beta q.root
  obtain ⟨M,hM⟩:=uniform_native_window_signed_fibre R hR
  have hp:=hM l.group HF F fs fd z hz HN HC _ bk j f hf C hC hfC
  exact ⟨hp.1,hp.2.1,hp.2.2.1⟩

end WP.V5.SignedRecords
