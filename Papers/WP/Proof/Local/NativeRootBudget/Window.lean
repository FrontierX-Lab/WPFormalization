import Papers.WP.Proof.Local.NativeRootBudget.AtPoint
import Papers.WP.Proof.Local.BoundedCarrierCodes.Physical
import Papers.WP.Proof.Geometry.OriginalMarkedCut.SourceBudgets

/-! An actual full-support primitive tuple in its genuine native frame
window bounds the TRUE selected root type. All image, area and labelled
descriptor comparisons are proved on the same actual factory. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.NativeRootBudget
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.JointSupport
open WP.V5.Local.WordLines WP.V5.Local.SupportConjugation WP.V5.Local.FixedTuple
open WP.V5.Local.TupleAnnular
open WP.V5.Local.BasedCarrier WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.FunnelConfinement WP.V5.ActualCutFibre WP.V5.CutCoreDictionary WP.V5.CutComponentFamily
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.FinitePrimitive
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

/-- Full actual region area identities give equality of Euler complexity.
This infers no metric or marking from a weak same-image statement. -/
theorem intrinsic_complexity_eq_of_image (B:BorderedGeometry.{u,v})
    (Q T:IntrinsicPiece B) (QD:IntrinsicRegionData B Q) (TD:IntrinsicRegionData B T)
    (hImage:Q.point '' intrinsicInterior Q.model=T.point '' intrinsicInterior T.model) :
    2*Q.model.genus+Q.model.cusps+Q.model.boundaries=
      2*T.model.genus+T.model.cusps+T.model.boundaries := by
  have ha:Q.model.surface.area univ=T.model.surface.area univ:=
    QD.area_image.symm.trans ((congrArg B.surface.area hImage).trans TD.area_image)
  have hr:=congrArg ENNReal.toReal ha
  rw [Q.model.gauss_bonnet,T.model.gauss_bonnet,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at hr
  have hmR:(Q.model.negativeEuler:ℝ)=(T.model.negativeEuler:ℝ):=by
    nlinarith [Real.pi_pos]
  have hm:Q.model.negativeEuler=T.model.negativeEuler:=by exact_mod_cast hmR
  have heQ:=Q.model.euler_eq
  have heT:=T.model.euler_eq
  omega

variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance windowDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance windowFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {k n:ℕ} (kappa:Fin k→Classes.Primitive l.group) (hi:Function.Injective kappa)
  (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
  (beta:Fin n≃ParabolicCuspClass l.group)
  (c:Fin (cutData B hc l kappa hi hs hd beta).components)
local notation "F"=>MarkedCut.orderedCut l.group kappa
local notation "hS"=>MarkedCut.orderedCut_simple l.group kappa hs
local notation "hD"=>MarkedCut.orderedCut_disjoint l.group kappa hd
local notation "z"=>componentPoint B hc l kappa hi hs hd beta c
local notation "hz"=>GlobalFactory.lift_mem l.group F _
local notation "HF"=>source_lift_finite_area B.surface hc l
local notation "N"=>componentNativeSurface B hc l kappa hi hs hd beta c
local notation "HN"=>actual_regularity (sourceGroup B.surface h) l F z HF hS hD hz
local notation "HC"=>nativeCut_source_core B hc h l F hS hD z hz

theorem native_window_root_type_bound (R:ℝ) (hR:0≤R) (j:ℕ)
    (a:PrimitiveDeckTuple (sourceGroup N HN) j)
    (ha:a∈relativeCoreSubset N (sourceGroup N HN) j)
    (x:PSL2) (hx:x∈windowFrames (sourceGroup N HN) R j a) :
    2*(cutData B hc l kappa hi hs hd beta).genus c+
      (cutData B hc l kappa hi hs hd beta).boundaryCount c≤rootCap R j+2 := by
  let b:Fin j→PSL2:=fun i=>(a.val i:PSL2)
  let P:=originalSupportingPieces B hc l
  have hb:∀i,b i∈sourceDeck N:=fun i=>(a.val i).property
  have hFull:wordHullFillsDomain N b:=ha
  have hp:=WP.V5.PreassignedCut.source_full_physical_support B hc l F hS hD z hz h P HN HC b hb hFull
  obtain ⟨E,hE⟩:=hp
  rw [filledImages_word_catalog] at hE
  obtain ⟨s,hsupport⟩:=hE
  have hdist:∀i,dist (x • UpperHalfPlane.I) (b i • (x • UpperHalfPlane.I))≤R:=by
    intro i
    rw [displacement_frame_basepoint]
    exact hx i
  have hbudget:=actual_tuple_cluster_budget_at B hc h l b E (x • UpperHalfPlane.I) R hR hdist s
  let Q:=pieceAt B hc l kappa hi hs hd beta c
  let T:=clusterSupport B hc h (shortBasedWords b) E P s.val s.property
  have hImage:Q.point '' intrinsicInterior Q.model=T.piece.point '' intrinsicInterior T.piece.model:=
    (WP.V5.CutFullSupport.originalPiece_image B hc l F hS hD z hz).trans
      ((WP.V5.PreassignedCut.sourceImage_eq B hc l F z).symm.trans hsupport)
  have he:=intrinsic_complexity_eq_of_image B Q T.piece
    (pieceAt_region B hc l kappa hi hs hd beta c) T.region hImage
  have hg:=pieceAt_genus B hc l kappa hi hs hd beta c
  have hbc:=sourceBoundaryCount B hc l kappa hi hs hd beta c
  have hcap:=hbudget.2.2.2
  change 2*Q.model.genus+Q.model.cusps+Q.model.boundaries=
    2*T.piece.model.genus+T.piece.model.cusps+T.piece.model.boundaries at he
  change 2*T.piece.model.genus+T.piece.model.cusps+T.piece.model.boundaries≤rootCap R j+2 at hcap
  rw [←hg,hbc]
  change 2*Q.model.genus+(Q.model.cusps+Q.model.boundaries)≤rootCap R j+2
  calc
    _ = 2*Q.model.genus+Q.model.cusps+Q.model.boundaries:=(Nat.add_assoc _ _ _).symm
    _ = 2*T.piece.model.genus+T.piece.model.cusps+T.piece.model.boundaries:=he
    _ ≤ _:=hcap

end WP.V5.NativeRootBudget
