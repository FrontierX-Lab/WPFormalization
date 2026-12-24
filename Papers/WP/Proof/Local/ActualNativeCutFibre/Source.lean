import Papers.WP.Proof.Local.ActualNativeCutFibre.Conjugacy
import Papers.WP.Proof.Local.ActualSignedFibre.Native
import Papers.WP.Proof.Local.ActualSignedFibre.Conjugacy

/-! Actual full-word-hull signed fibre transport for two true finite-cut
creators. Both frame laws are the original UNNORMALIZED complete quotient
laws. Integrability is transported as an equivalence, not assumed from a
Bochner default value or from finite area of the complete cover. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.ActualCutFibre
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WordLines
open WP.V5.Local.JointSupport WP.V5.Local.FrameConjugacy WP.V5.ActualSignedFibre
open WP.V5.Local.SupportFibreConjugacy WP.V5.ActualSupportFunctor
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open FiniteCut FiniteCut.RegionCompletion

variable (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hf : OrbitSurface.area l.group univ ≠ ⊤)
  (F₁ F₂ : Finset (Classes.Primitive l.group))
  (hs₁ : ∀ c ∈ F₁, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd₁ : ∀ c ∈ F₁, ∀ d ∈ F₁, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (hs₂ : ∀ c ∈ F₂, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd₂ : ∀ c ∈ F₂, ∀ d ∈ F₂, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z₁ z₂ : ℍ) (hz₁ : z₁ ∈ cutOpen l.group F₁) (hz₂ : z₂ ∈ cutOpen l.group F₂)
  (hΩ : ambientComponentImage l.group F₁ z₁=ambientComponentImage l.group F₂ z₂)
local notation "S₁" => finiteCutQuotientSurface l.group hf F₁ hs₁ hd₁ z₁ hz₁
local notation "S₂" => finiteCutQuotientSurface l.group hf F₂ hs₂ hd₂ z₂ hz₂
local notation "h₁" => actual_regularity Gamma l F₁ z₁ hf hs₁ hd₁ hz₁
local notation "h₂" => actual_regularity Gamma l F₂ z₂ hf hs₂ hd₂ hz₂
local notation "γ" => sameImageTransporter l.group F₁ F₂ z₁ z₂ hz₁ hΩ
local notation "hU" => sameImageTransporter_spec l.group F₁ F₂ z₁ z₂ hz₁ hΩ
variable (hCore₂ : (finiteCutQuotientSurface l.group hf F₂ hs₂ hd₂ z₂ hz₂).domain=
  CoreCover.coreDomain (sourceDeck (finiteCutQuotientSurface l.group hf F₂ hs₂ hd₂ z₂ hz₂)))

include hs₁ hd₁ hs₂ hd₂ hz₁ hz₂ hΩ hCore₂
/-- Native-core identification is produced for the first factory from the
second factory's normal core identity and their true same-image geometry. -/
theorem source_core_transport :
    (S₁).domain=CoreCover.coreDomain (sourceDeck S₁) := by
  rw [actual_sourceDeck Gamma l F₁ z₁ hf hs₁ hd₁ hz₁]
  apply actual_core_transport Gamma l F₁ F₂ z₁ z₂ γ hU
  simpa only [actual_sourceDeck Gamma l F₂ z₂ hf hs₂ hd₂ hz₂,
    finiteCutQuotientSurface_domain] using hCore₂

local notation "hc₁" => source_core_transport Gamma l hf F₁ F₂ hs₁ hd₁ hs₂ hd₂ z₁ z₂ hz₁ hz₂ hΩ hCore₂
local notation "G₁" => nativeCore l.group hf F₁ hs₁ hd₁ z₁ hz₁ h₁ hc₁
local notation "G₂" => nativeCore l.group hf F₂ hs₂ hd₂ z₂ hz₂ h₂ hCore₂

/-- The actual native core groups, not merely unlabeled metric surfaces,
are conjugate through the genuine ambient deck element. -/
theorem source_group_conjugacy :
    (G₁).val.val.group.map (MulAut.conj (l.equivalence γ : PSL2)).toMonoidHom=
      (G₂).val.val.group := by
  change (sourceDeck S₁).map (MulAut.conj (l.equivalence γ : PSL2)).toMonoidHom=sourceDeck S₂
  rw [actual_sourceDeck Gamma l F₁ z₁ hf hs₁ hd₁ hz₁,
    actual_sourceDeck Gamma l F₂ z₂ hf hs₂ hd₂ hz₂]
  exact actual_group_conjugacy Gamma l F₁ F₂ z₁ z₂ γ hU

/-- Exact SAME read-coordinate signed fibre, for all radii/orders/real
tests, before any bounded-test integrability theorem is used. -/
theorem actual_signed_fibre_eq (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ) :
    signedFibre G₁ R j f=signedFibre G₂ R j f :=
  signedFibre_conjugacy G₁ G₂ (l.equivalence γ : PSL2)
    (source_group_conjugacy Gamma l hf F₁ F₂ hs₁ hd₁ hs₂ hd₂ z₁ z₂ hz₁ hz₂ hΩ hCore₂) R j f

/-- True absolute-integrability transport on the original complete frame
laws. In particular this equivalence does not assert finite coarea. -/
theorem actual_integrable_iff (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ) :
    Integrable (signedFrameValue G₁ R j f) (frameMeasure (G₁).val) ↔
      Integrable (signedFrameValue G₂ R j f) (frameMeasure (G₂).val) := by
  let C : PSL2 := l.equivalence γ
  let hC := source_group_conjugacy Gamma l hf F₁ F₂ hs₁ hd₁ hs₂ hd₂ z₁ z₂ hz₁ hz₂ hΩ hCore₂
  have he : MeasurableEmbedding (frameMap (G₁).val (G₂).val C hC) :=
    (actualFrameEquiv (G₁).val (G₂).val C hC).measurableEmbedding
  have hmp := actual_frameMap_measurePreserving (G₁).val (G₂).val C hC
  have hi := hmp.integrable_comp_emb he (g := signedFrameValue G₂ R j f)
  have hp : signedFrameValue G₂ R j f ∘ frameMap (G₁).val (G₂).val C hC=
      signedFrameValue G₁ R j f := funext (signedFrameValue_conjugacy G₁ G₂ C hC R j f)
  rw [hp] at hi
  exact hi

/-- The NN absolute/positive/negative fibres also agree literally. -/
theorem actual_nonnegative_fibre_eq (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞)
    (hfMeas : Measurable f) : actualFibre R j f G₁=actualFibre R j f G₂ :=
  supportCoordinateFibre_conjugacy G₁ G₂ (l.equivalence γ : PSL2)
    (source_group_conjugacy Gamma l hf F₁ F₂ hs₁ hd₁ hs₂ hd₂ z₁ z₂ hz₁ hz₂ hΩ hCore₂) R j f hfMeas

end WP.V5.ActualCutFibre
