import Papers.WP.Proof.Local.ActualNativeCutFibre.Source
import Papers.WP.Proof.Geometry.ActualFiniteCutCompletion.SourceLift
import Papers.WP.Proof.Topology.ActualFiniteCutSameImageCompletion

/-! Two TRUE original-source finite-cut creators, possibly from different
cuts, have a genuine completion/slot/fibre dictionary. Arbitrary weak
CutComponentRealization records are deliberately not quantified here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.ActualCutFibre
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Stage1 WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicCompletionGeometry WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open FiniteCut FiniteCut.IntrinsicBoundary FiniteCut.RegionCompletion
open WP.V5.ActualSignedFibre

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (F₁ F₂ : Finset (Classes.Primitive l.group))
  (hs₁ : ∀ c ∈ F₁, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd₁ : ∀ c ∈ F₁, ∀ d ∈ F₁, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (hs₂ : ∀ c ∈ F₂, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd₂ : ∀ c ∈ F₂, ∀ d ∈ F₂, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z₁ z₂ : ℍ) (hz₁ : z₁ ∈ cutOpen l.group F₁) (hz₂ : z₂ ∈ cutOpen l.group F₂)
local notation "HF" => CoherentLift.source_lift_finite_area B.surface hc l
local notation "P₁" => intrinsicPiece l.group F₁ z₁ hz₁ HF hs₁ hd₁
local notation "P₂" => intrinsicPiece l.group F₂ z₂ hz₂ HF hs₂ hd₂
local notation "Q₁" => IntrinsicULift.sourcePiece B hc l P₁
local notation "Q₂" => IntrinsicULift.sourcePiece B hc l P₂

/-- Same original-source image is converted to equality of ACTUAL ambient
SL cut images through the fixed coherent source isometry. -/
theorem source_image_to_ambient
    (hΩ : (Q₁).point '' intrinsicInterior (Q₁).model=
      (Q₂).point '' intrinsicInterior (Q₂).model) :
    ambientComponentImage l.group F₁ z₁=ambientComponentImage l.group F₂ z₂ := by
  rw [IntrinsicULift.sourcePiece_image,IntrinsicULift.sourcePiece_image] at hΩ
  have hn := (Set.image_injective.mpr (CoherentLift.sourceIsometry B.surface hc l).injective) hΩ
  exact sameImage_open_image l.group F₁ F₂ z₁ z₂ HF hz₁ hz₂ hs₁ hd₁ hs₂ hd₂ hn

/-- A genuine metric completion for different actual cuts, with no desired
isometry or marking/fibre equality among its input fields. -/
def sourcePairCompletion
    (hΩ : (Q₁).point '' intrinsicInterior (Q₁).model=
      (Q₂).point '' intrinsicInterior (Q₂).model) : SameImageCompletionData Q₁ Q₂ := by
  rw [IntrinsicULift.sourcePiece_image,IntrinsicULift.sourcePiece_image] at hΩ
  have hn := (Set.image_injective.mpr (CoherentLift.sourceIsometry B.surface hc l).injective) hΩ
  exact ActualCompletion.sourcePieceCompletion B hc l P₁ P₂
    (sameImageCompletion l.group F₁ F₂ z₁ z₂ HF hz₁ hz₂ hs₁ hd₁ hs₂ hd₂ hn)

/-- Complete formal circles are matched, including repeated ambient sides;
the map induces the actual π₁ bijection at every point. This theorem does
not infer exact primitive labels from image equality alone. -/
theorem sourcePairCompletion_dictionary
    (hΩ : (Q₁).point '' intrinsicInterior (Q₁).model=
      (Q₂).point '' intrinsicInterior (Q₂).model) :
    let e:=sourcePairCompletion B hc l F₁ F₂ hs₁ hd₁ hs₂ hd₂ z₁ z₂ hz₁ hz₂ hΩ
    (∀ p, (Q₂).point (e.point p)=(Q₁).point p) ∧
    (∀ p, p ∈ intrinsicBoundary (Q₁).model ↔ e.point p ∈ intrinsicBoundary (Q₂).model) ∧
    (∀ i, e.point '' (Q₁).model.curves.trace ((Q₁).boundary.curve i)=
      (Q₂).model.curves.trace ((Q₂).boundary.curve (IntrinsicCompletion.slotEquiv e i))) ∧
    (∀ p, Function.Bijective (FundamentalGroup.map
      (⟨e.point,e.point.continuous⟩ : C((Q₁).model.surface.Point,(Q₂).model.surface.Point)) p)) := by
  let e:=sourcePairCompletion B hc l F₁ F₂ hs₁ hd₁ hs₂ hd₂ z₁ z₂ hz₁ hz₂ hΩ
  exact ⟨e.ambient,e.boundary,IntrinsicCompletion.slotEquiv_trace e,
    IntrinsicCompletion.completion_pi1_bijective e⟩

include h in
/-- The genuine completion's SAME physical image now identifies the full
word-hull signed fibres, not just their intrinsic point types. -/
theorem sourcePair_signed_fibres
    (hΩ : (Q₁).point '' intrinsicInterior (Q₁).model=
      (Q₂).point '' intrinsicInterior (Q₂).model)
    (hCore₂ : (P₂).model.surface.domain=CoreCover.coreDomain (sourceDeck (P₂).model.surface))
    (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ) :
    let h₁:=actual_regularity (sourceGroup B.surface h) l F₁ z₁ HF hs₁ hd₁ hz₁
    let h₂:=actual_regularity (sourceGroup B.surface h) l F₂ z₂ HF hs₂ hd₂ hz₂
    ∃ hCore₁ : (P₁).model.surface.domain=CoreCover.coreDomain (sourceDeck (P₁).model.surface),
      signedFibre (nativeCore l.group HF F₁ hs₁ hd₁ z₁ hz₁ h₁ hCore₁) R j f=
        signedFibre (nativeCore l.group HF F₂ hs₂ hd₂ z₂ hz₂ h₂ hCore₂) R j f ∧
      (Integrable (signedFrameValue (nativeCore l.group HF F₁ hs₁ hd₁ z₁ hz₁ h₁ hCore₁) R j f)
          (frameMeasure (nativeCore l.group HF F₁ hs₁ hd₁ z₁ hz₁ h₁ hCore₁).val) ↔
        Integrable (signedFrameValue (nativeCore l.group HF F₂ hs₂ hd₂ z₂ hz₂ h₂ hCore₂) R j f)
          (frameMeasure (nativeCore l.group HF F₂ hs₂ hd₂ z₂ hz₂ h₂ hCore₂).val)) := by
  let ho:=source_image_to_ambient B hc l F₁ F₂ hs₁ hd₁ hs₂ hd₂ z₁ z₂ hz₁ hz₂ hΩ
  refine ⟨source_core_transport (sourceGroup B.surface h) l HF F₁ F₂ hs₁ hd₁ hs₂ hd₂ z₁ z₂ hz₁ hz₂ ho hCore₂,?_,?_⟩
  · exact actual_signed_fibre_eq (sourceGroup B.surface h) l HF F₁ F₂ hs₁ hd₁ hs₂ hd₂ z₁ z₂ hz₁ hz₂ ho hCore₂ R j f
  · exact actual_integrable_iff (sourceGroup B.surface h) l HF F₁ F₂ hs₁ hd₁ hs₂ hd₂ z₁ z₂ hz₁ hz₂ ho hCore₂ R j f

end WP.V5.ActualCutFibre
