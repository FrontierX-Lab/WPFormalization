import Papers.WP.Proof.Local.DisjointCarriers.Incidences
import Papers.WP.Proof.Local.PhysicalCarrierPairs.Double
import Papers.WP.Proof.Local.GenuineCutSupport.Native

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.CommonCutFibres
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation WP.V5.Local.CutSimplicity
open WP.V5.Local.CarrierPartition WP.V5.Local.Representation WP.V5.Local.PhysicalReindex WP.V5.Stage1.TrueCutRecording
open WP.V5.Local.FixedTuple WP.V5.Local.TupleIntegral WP.V5.Local.SupportEvent
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.CutSupport WP.V5.BoundedCodes WP.V5.ActualSupportFunctor
open WP.V5.ActualCutFibre
open WP.V5.CutComponentFamily WP.V5.CutCoreDictionary WP.V5.Local.NativeCoreEmbedding WP.V5.Local.NativeCoreDeck
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open FiniteCut FiniteCut.IntrinsicBoundary FiniteCut.RegionCompletion
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (kappa : Fin r→Classes.Primitive l.group) (hi : Function.Injective kappa)
  (hs : ∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
  (SP : SupportingPieceClassics B hc)

/-- A genuine child of ANY actual common cut with SAME original carrier
image has exactly the ORIGINAL physical NN fibre. The reference word
presentation and all native conjugacy/primitive-support identities are
supplied internally; equality of fibre values is not an extra premise. -/
theorem actual_child_fibre_eq_original_physical
    (Y : CarrierImage B hc SP) (c : Fin (cutData B hc l kappa hi hs hd beta).components)
    (hY : Y.val=(pieceAt B hc l kappa hi hs hd beta c).point ''
      intrinsicInterior (pieceAt B hc l kappa hi hs hd beta c).model)
    (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f) :
    actualFibre R j f (actualComponentCoreGroup B hc h l kappa hi hs hd beta c)=
      physicalCarrierFibre B hc h SP R j f Y:=by
  obtain ⟨W,D,s,hPresentation⟩:=carrierImage_has_word_presentation B hc h SP Y
  obtain ⟨hzR,hsR,hdR,_hsource⟩:=exists_reference_native_source B hc h W D SP l s
  let FN:=MarkedCut.orderedCut l.group kappa
  let hSN:=MarkedCut.orderedCut_simple l.group kappa hs
  let hDN:=MarkedCut.orderedCut_disjoint l.group kappa hd
  let z:=componentPoint B hc l kappa hi hs hd beta c
  have hz : z∈cutOpen l.group FN:=GlobalFactory.lift_mem l.group FN _
  have hImage : (WP.V5.Stage1.IntrinsicULift.sourcePiece B hc l
      (intrinsicPiece l.group FN z hz (source_lift_finite_area B.surface hc l) hSN hDN)).point ''
      intrinsicInterior (WP.V5.Stage1.IntrinsicULift.sourcePiece B hc l
        (intrinsicPiece l.group FN z hz (source_lift_finite_area B.surface hc l) hSN hDN)).model=
      WP.V5.Local.FilledComponent.filledInterior B hc h W D SP s:=by
    exact hY.symm.trans hPresentation
  have he:=actual_source_nn_eq_physical B hc h W D SP l s hzR hsR hdR FN hSN hDN z hz hImage R j f hf
  let I:=fun Z : Set B.surface.Point=>
    ∫⁻fr,quotientTupleSum (sourceGroup B.surface h) R j (ambientPhysicalTupleSubset B hc h SP Z j)
      (ambientPhysicalTupleSubset_invariant B hc h SP Z j) f fr ∂frameMeasure (sourceGroup B.surface h)
  let NF:=finiteCutQuotientSurface l.group (source_lift_finite_area B.surface hc l) FN hSN hDN z hz
  let HNF:=actual_regularity (sourceGroup B.surface h) l FN z
    (source_lift_finite_area B.surface hc l) hSN hDN hz
  let HCF:=nativeCut_source_core B hc h l FN hSN hDN z hz
  let HIF:=pieceDomain_interior_nonempty l.group FN z hz
  let K:=WP.V5.Local.JointSupport.sourceCoreGroup NF HNF HCF HIF
  have hDeck : sourceDeck NF=(actualComponentCoreGroup B hc h l kappa hi hs hd beta c).val.val.group:=
    nativeCut_sourceDeck B hc h l FN hSN hDN z hz
  have hGroup : sourceGroup NF HNF=(actualComponentCoreGroup B hc h l kappa hi hs hd beta c).val:=by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact Set.ext (fun a=>show a∈sourceDeck NF ↔
      a∈(actualComponentCoreGroup B hc h l kappa hi hs hd beta c).val.val.group from hDeck ▸ Iff.rfl)
  have hCore : K=actualComponentCoreGroup B hc h l kappa hi hs hd beta c:=Subtype.ext hGroup
  rw [←hCore]
  exact he.trans (congrArg I hPresentation).symm

end WP.V5.Stage1.CommonCutFibres
