import Papers.WP.Proof.Local.ActualNativeCutFibre.Completion
import Papers.WP.Proof.Local.PositiveTupleExpansion.CarrierIF
import Papers.WP.Proof.Local.NativeCoreEmbedding.ReferenceImage

/-! The complete physical carrier fibre I_f is linked to the SAME actual
finite-cut core, with no change in read tuple, arity, radius or frame law. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.ActualCutFibre
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.JointSupport
open WP.V5.Local.WordLines WP.V5.Local.SupportConjugation WP.V5.Local.SupportCosets
open WP.V5.Local.NativeCoreDeck WP.V5.Local.NativeCoreEmbedding WP.V5.Local.CoreSL
open WP.V5.Local.BasedCarrier WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries
open WP.V5.Local.FilledComponent WP.V5.Local.CosetUnfolding
open WP.V5.Stage1 WP.V5.Stage1.CyclicModels WP.V5.Stage1.PositiveTupleSplit
open WP.V5.ActualSignedFibre WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open FiniteCut FiniteCut.IntrinsicBoundary FiniteCut.RegionCompletion

/-- The SAME actual source group is substituted in the full dependent
source integral. No second geometry, arbitrary model or fibre value occurs. -/
theorem signedFibre_eq_nativeIFibre (S : QuotientSurface.{u}) (h : DeckRegularity S)
    (hCore : S.domain=CoreCover.coreDomain (sourceDeck S)) (hi : (interior S.domain).Nonempty)
    (Gamma : SurfaceGroup) (hGroup : sourceDeck S=Gamma.val.group)
    (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ) :
    signedFibre (sourceCoreGroup S h hCore hi) R j f=nativeIFibre S h hCore Gamma hGroup R j f := by
  have hg : sourceGroup S h=Gamma := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact Set.ext (fun a => show a∈sourceDeck S ↔ a∈Gamma.val.group from hGroup ▸ Iff.rfl)
  let J := fun d : {Delta : SurfaceGroup // sourceDeck S=Delta.val.group} =>
    nativeIFibre S h hCore d.val d.property R j f
  have hp : (⟨sourceGroup S h,rfl⟩ : {Delta : SurfaceGroup // sourceDeck S=Delta.val.group})=
      ⟨Gamma,hGroup⟩ := Subtype.ext hg
  exact (signedFibre_eq_source_integral S h hCore hi R j f).trans (congrArg J hp)

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W) (SP : SupportingPieceClassics B hc)
  (l : SL2Lift (sourceDeck B.surface)) (s : SupportCluster B hc h W D)
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (hz : referencePoint B hc h W D SP s ∈ cutOpen l.group (fullCutSL B hc h W D SP l))
  (hs : ∀ c ∈ fullCutSL B hc h W D SP l,
    InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
  (hd : ∀ c ∈ fullCutSL B hc h W D SP l, ∀ d ∈ fullCutSL B hc h W D SP l,c≠d→
    Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
local notation "HF" => CoherentLift.source_lift_finite_area B.surface hc l
local notation "FR" => fullCutSL B hc h W D SP l
local notation "zr" => referencePoint B hc h W D SP s
local notation "PR" => intrinsicPiece l.group FR zr hz HF hs hd
local notation "QR" => IntrinsicULift.sourcePiece B hc l PR
local notation "SR" => referenceNativeSurface B hc h W D SP l s hz hs hd
include hz hs hd

/-- This genuine reference factory projects onto the WHOLE original Y,
not merely a subset or one loop. The coherent map and actual cut orbit
covering dictionary supply the equality. -/
theorem reference_source_piece_image :
    (QR).point '' intrinsicInterior (QR).model=filledInterior B hc h W D SP s := by
  rw [IntrinsicULift.sourcePiece_image]
  change CoherentLift.sourceIsometry B.surface hc l ''
    (closedPieceAmbientMap l.group FR zr ''
      intrinsicInterior (FiniteCut.OriginalBD.borderedGeometry l.group FR zr hz HF hs hd))=_
  rw [ambient_image_interior]
  change CoherentLift.sourceIsometry B.surface hc l ''
    (OrbitSurface.projection l.group '' cutComponent l.group FR zr)=_
  rw [Set.image_image]
  have he : (fun x : ℍ=>CoherentLift.sourceIsometry B.surface hc l (OrbitSurface.projection l.group x))=B.surface.project :=
    funext (CoherentLift.sourceIsometry_projection B.surface hc l)
  rw [he,reference_component_eq B hc h W D SP l s]
  exact referenceLift_project_image B hc h W D SP
    (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification_of_lift (sourceGroup B.surface h) l) s

/-- Actual complete-cover I_f is the literal original physical carrier
integral for ALL arities/radii/real tests. This is a spatial identity only. -/
theorem reference_signed_fibre_eq_carrier (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ) :
    signedFibre (nativeCore l.group HF FR hs hd zr hz
      (actual_regularity (sourceGroup B.surface h) l FR zr HF hs hd hz)
      (reference_native_core_source B hc h W D SP l s hz hs hd)) R j f=
      carrierFrameIntegral B hc h SP W D s R j f := by
  rw [carrierFrameIntegral_eq_nativeIFibre B hc h W D SP l s hz hs hd]
  exact signedFibre_eq_nativeIFibre SR
    (actual_regularity (sourceGroup B.surface h) l FR zr HF hs hd hz)
    (reference_native_core_source B hc h W D SP l s hz hs hd)
    (pieceDomain_interior_nonempty l.group FR zr hz)
    (subgroupSurface (sourceGroup B.surface h) (referenceStabilizer B hc h W D SP s))
    (reference_native_sourceDeck B hc h W D SP l s hz hs hd) R j f

variable (F : Finset (Classes.Primitive l.group))
  (hFsimple : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hFdisjoint : ∀ c ∈ F, ∀ d ∈ F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z : ℍ) (hzF : z∈cutOpen l.group F)
local notation "PF" => intrinsicPiece l.group F z hzF HF hFsimple hFdisjoint
local notation "QF" => IntrinsicULift.sourcePiece B hc l PF

/-- For ANY true finite-cut creator of the SAME physical Y, its literal
full-word-hull signed I_f is the original source carrier integral. The only
identification hypothesis is the normal ambient image of this ACTUAL
factory; no isometry, desired fibre equality or integrability is assumed. -/
theorem actual_source_fibre_eq_carrier
    (hImage : (QF).point '' intrinsicInterior (QF).model=filledInterior B hc h W D SP s)
    (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ) :
    ∃ hCoreF : (PF).model.surface.domain=CoreCover.coreDomain (sourceDeck (PF).model.surface),
      signedFibre (nativeCore l.group HF F hFsimple hFdisjoint z hzF
        (actual_regularity (sourceGroup B.surface h) l F z HF hFsimple hFdisjoint hzF) hCoreF) R j f=
        carrierFrameIntegral B hc h SP W D s R j f := by
  have hΩ := hImage.trans (reference_source_piece_image B hc h W D SP l s hz hs hd).symm
  obtain ⟨hCoreF,hfibre,_hi⟩ := sourcePair_signed_fibres B hc h l F FR hFsimple hFdisjoint hs hd z zr hzF hz hΩ
    (reference_native_core_source B hc h W D SP l s hz hs hd) R j f
  exact ⟨hCoreF,hfibre.trans (reference_signed_fibre_eq_carrier B hc h W D SP l s hz hs hd R j f)⟩

end WP.V5.ActualCutFibre
