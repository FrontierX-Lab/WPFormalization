import Papers.WP.Proof.Local.BoundedCarrierCodes.Global
import Papers.WP.Proof.Local.ActualNativeCutFibre.Reference
import Papers.WP.Proof.Local.PhysicalReindex.Integral
import Papers.WP.Proof.Local.FrameHaar.Geometry

/-! The computed native fibre is connected back to the ORIGINAL physical
carrier term, with its SAME actual ambient quotient-frame law. No fibre
equality, perimeter estimate or integration law is a new source field. -/
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.BoundedCodes
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WordLines WP.V5.Local.JointSupport
open WP.V5.Local.SupportEvent WP.V5.Stage1.CyclicModels
open WP.V5.Local.BasedCarrier WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries WP.V5.Local.FilledComponent
open WP.V5.Local.SupportConjugation WP.V5.Local.SupportCosets WP.V5.Local.CosetUnfolding
open WP.V5.Local.NativeCoreDeck WP.V5.Local.NativeCoreEmbedding WP.V5.Local.CoreSL
open WP.V5.Local.FixedTuple WP.V5.Local.SupportEquivalence WP.V5.Local.PhysicalReindex
open WP.V5.Local.CarrierPartition WP.V5.Local.FrameHaar
open WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.ActualCutFibre WP.V5.ActualSupportFunctor
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.CutComponentFamily
open WP.V5.CutCoreDictionary
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open FiniteCut.IntrinsicBoundary FiniteCut.RegionCompletion

/-- Literal original fixed-physical-support NN term in the ambient actual
frame integral. No normalized measure, substitute fibre or decoder. -/
def physicalCarrierFibre (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
    (h:DeckRegularity B.surface) (SP:SupportingPieceClassics B hc)
    (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞) (Y:CarrierImage B hc SP) : ℝ≥0∞:=
  ∫⁻fr,quotientTupleSum (sourceGroup B.surface h) R j
    (ambientPhysicalTupleSubset B hc h SP Y.val j)
    (ambientPhysicalTupleSubset_invariant B hc h SP Y.val j) f fr
      ∂frameMeasure (sourceGroup B.surface h)

section Reference
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (W:Finset PSL2) (D:WordRootFamily (sourceGroup B.surface h) W)
  (SP:SupportingPieceClassics B hc) (l:SL2Lift (sourceDeck B.surface))
  (s:SupportCluster B hc h W D)
local instance physicalDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance physicalFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable (hz:referencePoint B hc h W D SP s∈cutOpen l.group (fullCutSL B hc h W D SP l))
  (hs:∀c∈fullCutSL B hc h W D SP l,
    InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
  (hd:∀c∈fullCutSL B hc h W D SP l,∀d∈fullCutSL B hc h W D SP l,c≠d→
    Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
local notation "N"=>referenceNativeSurface B hc h W D SP l s hz hs hd
local notation "HN"=>reference_native_regularity B hc h W D SP l s hz hs hd
local notation "HC"=>reference_native_core_source B hc h W D SP l s hz hs hd
local notation "HI"=>pieceDomain_interior_nonempty l.group (fullCutSL B hc h W D SP l)
  (referencePoint B hc h W D SP s) hz
local notation "H"=>subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s)

theorem reference_nn_eq_physical (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f) :
    actualFibre R j f (sourceCoreGroup N HN HC HI)=
      ∫⁻fr,quotientTupleSum (sourceGroup B.surface h) R j
        (ambientPhysicalTupleSubset B hc h SP (filledInterior B hc h W D SP s) j)
        (ambientPhysicalTupleSubset_invariant B hc h SP (filledInterior B hc h W D SP s) j) f fr
          ∂frameMeasure (sourceGroup B.surface h) := by
  have hGroup:sourceDeck N=(H).val.group:=reference_native_sourceDeck B hc h W D SP l s hz hs hd
  have he:=supportCoordinateFibre_eq_source_quotient_fibre N HN HC HI R j f hf
  have hg:sourceGroup N HN=H:=by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact Set.ext (fun a=>show a∈sourceDeck N↔a∈(H).val.group from hGroup ▸ Iff.rfl)
  let J:=fun d:{Gamma:SurfaceGroup//sourceDeck N=Gamma.val.group}=>
    ∫⁻fr,quotientTupleSum d.val R j (relativeCoreSubset N d.val j)
      (relativeCoreSubset_invariant N HN HC d.val d.property j) f fr ∂frameMeasure d.val
  have hp:(⟨sourceGroup N HN,rfl⟩:{Gamma:SurfaceGroup//sourceDeck N=Gamma.val.group})=⟨H,hGroup⟩:=
    Subtype.ext hg
  have heJ:actualFibre R j f (sourceCoreGroup N HN HC HI)=J ⟨sourceGroup N HN,rfl⟩:=he
  have hnative:actualFibre R j f (sourceCoreGroup N HN HC HI)=J ⟨H,hGroup⟩:=
    heJ.trans (congrArg J hp)
  rw [physical_support_orbital_integral B hc h W D SP l s fixedFrameHaarGeometry R j f hf]
  let I:=fun d:{T:Set (PrimitiveDeckTuple (H) j)//ConjugationInvariant (H) j T}=>
    ∫⁻fr,quotientTupleSum (H) R j d.val d.property f fr ∂frameMeasure (H)
  let Uambient:{T:Set (PrimitiveDeckTuple (H) j)//ConjugationInvariant (H) j T}:=
    ⟨ambientSupportSubset B hc h W D SP s j,local_support_conjugation_invariant B hc h W D SP s j⟩
  let Urel:{T:Set (PrimitiveDeckTuple (H) j)//ConjugationInvariant (H) j T}:=
    ⟨relativeCoreSubset N (H) j,relativeCoreSubset_invariant N HN HC (H) hGroup j⟩
  have hU:Uambient=Urel:=Subtype.ext (ambientSupportSubset_eq_relativeCoreSubset B hc h W D SP l s hz hs hd j)
  exact hnative.trans (congrArg I hU).symm

variable (F:Finset (Classes.Primitive l.group))
  (hFsimple:∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hFdisjoint:∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z:ℍ) (hzF:z∈cutOpen l.group F)
local notation "HF"=>source_lift_finite_area B.surface hc l
local notation "PF"=>intrinsicPiece l.group F z hzF HF hFsimple hFdisjoint
local notation "QF"=>WP.V5.Stage1.IntrinsicULift.sourcePiece B hc l PF
local notation "NF"=>finiteCutQuotientSurface l.group HF F hFsimple hFdisjoint z hzF
local notation "HNF"=>actual_regularity (sourceGroup B.surface h) l F z HF hFsimple hFdisjoint hzF
local notation "HCF"=>nativeCut_source_core B hc h l F hFsimple hFdisjoint z hzF
local notation "HIF"=>pieceDomain_interior_nonempty l.group F z hzF

include hz hs hd in
theorem actual_source_nn_eq_physical
    (hImage:(QF).point '' intrinsicInterior (QF).model=filledInterior B hc h W D SP s)
    (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f) :
    actualFibre R j f (sourceCoreGroup NF HNF HCF HIF)=
      ∫⁻fr,quotientTupleSum (sourceGroup B.surface h) R j
        (ambientPhysicalTupleSubset B hc h SP (filledInterior B hc h W D SP s) j)
        (ambientPhysicalTupleSubset_invariant B hc h SP (filledInterior B hc h W D SP s) j) f fr
          ∂frameMeasure (sourceGroup B.surface h) := by
  have hOmega:=hImage.trans (reference_source_piece_image B hc h W D SP l s hz hs hd).symm
  have ho:=source_image_to_ambient B hc l F (fullCutSL B hc h W D SP l)
    hFsimple hFdisjoint hs hd z (referencePoint B hc h W D SP s) hzF hz hOmega
  have he:=actual_nonnegative_fibre_eq (sourceGroup B.surface h) l HF
    F (fullCutSL B hc h W D SP l) hFsimple hFdisjoint hs hd
    z (referencePoint B hc h W D SP s) hzF hz ho HC R j f hf
  exact he.trans (reference_nn_eq_physical B hc h W D SP l s hz hs hd R j f hf)
end Reference

variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance originalDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance originalFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group) (SP:SupportingPieceClassics B hc)

/-- Exact all-radius/order NN equality to the ORIGINAL physical carrier
frame term. The SAME carrier's true normalized boundary cut is constructed;
its source image and the reference word presentation are supplied internally.
No given sameImage/box/fibre-equality premise remains. -/
theorem carrierNativeFibre_eq_physical (R:ℝ) (j:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f) (Y:CarrierImage B hc SP) :
    carrierNativeFibre B hc h l beta SP R j f Y=physicalCarrierFibre B hc h SP R j f Y := by
  obtain ⟨W,D,s,hY⟩:=carrierImage_has_word_presentation B hc h SP Y
  obtain ⟨hzR,hsR,hdR,_hsource⟩:=exists_reference_native_source B hc h W D SP l s
  let q:=carrierRecord B hc l beta SP Y
  let kappa:=nativeEdges B hc l q.catalogue
  let hi:=nativeEdges_injective B hc l q.catalogue
  let hS:=nativeEdges_simple B hc l q.catalogue q.simple
  let hD:=nativeEdges_disjoint B hc l q.catalogue q.disjoint
  let FN:=MarkedCut.orderedCut l.group kappa
  let hSN:=MarkedCut.orderedCut_simple l.group kappa hS
  let hDN:=MarkedCut.orderedCut_disjoint l.group kappa hD
  let z:=componentPoint B hc l kappa hi hS hD beta q.root
  have hz:z∈cutOpen l.group FN:=GlobalFactory.lift_mem l.group FN _
  have hImage:(WP.V5.Stage1.IntrinsicULift.sourcePiece B hc l
      (intrinsicPiece l.group FN z hz (source_lift_finite_area B.surface hc l) hSN hDN)).point ''
      intrinsicInterior (WP.V5.Stage1.IntrinsicULift.sourcePiece B hc l
        (intrinsicPiece l.group FN z hz (source_lift_finite_area B.surface hc l) hSN hDN)).model=
      filledInterior B hc h W D SP s:=
    (selectedRoot_image B hc l beta SP Y).symm.trans ((normalized_image B hc l SP Y).trans hY)
  have he:=actual_source_nn_eq_physical B hc h W D SP l s hzR hsR hdR FN hSN hDN z hz hImage R j f hf
  let I:=fun Z:Set B.surface.Point=>
    ∫⁻fr,quotientTupleSum (sourceGroup B.surface h) R j
      (ambientPhysicalTupleSubset B hc h SP Z j)
      (ambientPhysicalTupleSubset_invariant B hc h SP Z j) f fr
        ∂frameMeasure (sourceGroup B.surface h)
  exact he.trans (congrArg I hY).symm

/-- The active ORIGINAL source family, using its literal ambient physical
frame integral rather than a native-value predicate or a recording range. -/
def PhysicalActiveCarrier (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞) :=
  {Y:CarrierImage B hc SP // physicalCarrierFibre B hc h SP R j f Y≠0}

/-- Genuine global correspondence for the ORIGINAL physical carrier
functional. Both surjectivity and SAME carrier/record were proved above. -/
def physicalActiveCarrierEquiv (R:ℝ) (hR:0≤R) (j:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f) :
    PhysicalActiveCarrier B hc h SP R j f≃ActiveStarRecord B hc h l beta R j f :=
  (show PhysicalActiveCarrier B hc h SP R j f≃ActiveCarrier B hc h l beta SP R j f from
    Equiv.subtypeEquivRight (fun Y=>by
      have he:=carrierNativeFibre_eq_physical B hc h l beta SP R j f hf Y
      constructor
      · intro hp hn
        exact hp (he.symm.trans hn)
      · intro hn hp
        exact hn (he.trans hp))).trans
    (activeCarrierEquiv B hc h l beta SP R j f hR hf)

include l beta in
theorem physicalActiveCarrier_finite (R:ℝ) (hR:0≤R) (j:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f) :
    Finite (PhysicalActiveCarrier B hc h SP R j f) := by
  letI:=activeStarRecord_finite B hc h l beta SP R j f hR hf
  exact Finite.of_injective (physicalActiveCarrierEquiv B hc h l beta SP R hR j f hf)
    (physicalActiveCarrierEquiv B hc h l beta SP R hR j f hf).injective

/-- Global geometric reindexing of the ORIGINAL physical NN carrier sum
onto ALL genuine native star records, with zero terms retained correctly.
This asserts neither a slot quotient nor a WP expectation formula. -/
theorem tsum_physical_carriers_eq_star_records (R:ℝ) (hR:0≤R) (j:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f) :
    (∑'Y:CarrierImage B hc SP,physicalCarrierFibre B hc h SP R j f Y)=
      ∑'q:StarRecord B hc l beta,starFibre B hc l beta h R j f q := by
  let e:=physicalActiveCarrierEquiv B hc h l beta SP R hR j f hf
  calc
    _ = ∑'Y:PhysicalActiveCarrier B hc h SP R j f,
        physicalCarrierFibre B hc h SP R j f Y.val :=
      (tsum_subtype_support (fun Y:CarrierImage B hc SP=>physicalCarrierFibre B hc h SP R j f Y)).symm
    _ = ∑'Y:PhysicalActiveCarrier B hc h SP R j f,
        starFibre B hc l beta h R j f (e Y).val := by
      apply tsum_congr
      intro Y
      exact (carrierNativeFibre_eq_physical B hc h l beta SP R j f hf Y.val).symm
    _ = ∑'q:ActiveStarRecord B hc h l beta R j f,starFibre B hc l beta h R j f q.val :=
      e.tsum_eq (fun q:ActiveStarRecord B hc h l beta R j f=>starFibre B hc l beta h R j f q.val)
    _ = _ := tsum_subtype_support (fun q:StarRecord B hc l beta=>starFibre B hc l beta h R j f q)

end WP.V5.BoundedCodes
