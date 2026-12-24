import Papers.WP.Proof.Local.IntrinsicLift.CoreGroups
import Papers.WP.Proof.Local.ActualSignedFibre.Conjugacy
import Papers.WP.Proof.Geometry.ActualCorePI1.ActualOrbit

/-! The genuinely produced conjugacy identifies the original SAME-Y signed
quotient-frame fibre with the represented actual-cut fibre. The complete frame
measures stay UNNORMALIZED; no WP disintegration, length cutoff or finite
coarea of the native complete cover is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.IntrinsicLift
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.WordLines WP.V5.Local.JointSupport
open WP.V5.Local.CarrierIntegrability
open WP.V5.Local.FixedTuple WP.V5.Local.SupportConjugation WP.V5.Local.TupleIntegral
open WP.V5.ActualSignedFibre WP.V5.ActualSupportFunctor WP.V5.Local.FrameConjugacy
open WP.V5.Local.SupportFibreConjugacy
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

section NormalPieces

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (Q₁ Q₂ : IntrinsicPiece B) (a₁ a₂ : PSL2)
  (hi₁ : (interior Q₁.model.surface.domain).Nonempty)
  (hp₁ : ∀z∈Q₁.model.surface.domain,
    Q₁.point (Q₁.model.surface.project z)=B.surface.project (a₁ • z))
  (hp₂ : ∀z∈Q₂.model.surface.domain,
    Q₂.point (Q₂.model.surface.project z)=B.surface.project (a₂ • z))
  (hY : Q₁.point '' intrinsicInterior Q₁.model=Q₂.point '' intrinsicInterior Q₂.model)
  (h₁ : DeckRegularity Q₁.model.surface)
  (hCore₁ : Q₁.model.surface.domain=CoreCover.coreDomain (sourceDeck Q₁.model.surface))
  (Γ₂ : CoreGroup) (C₂ : CoreCoordinateRealization Q₂.model.surface Γ₂.val)

local notation "Γ₁" => sourceCoreGroup Q₁.model.surface h₁ hCore₁ hi₁

include hc hi₁ hp₁ hp₂ hY h₁ hCore₁ C₂

/-- The actual SAME-Y original source integral is the actual represented
cut fibre for ALL radii, orders and real tests. Equality of Bochner integrals
is accompanied below by a separate true integrability equivalence. -/
theorem source_represented_signed_fibre (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ) :
    (∫ fr, signedQuotientTupleSum (sourceGroup Q₁.model.surface h₁) R j
      (relativeCoreSubset Q₁.model.surface (sourceGroup Q₁.model.surface h₁) j)
      (relativeCoreSubset_invariant Q₁.model.surface h₁ hCore₁
        (sourceGroup Q₁.model.surface h₁) rfl j) f fr
        ∂frameMeasure (sourceGroup Q₁.model.surface h₁))=signedFibre Γ₂ R j f := by
  obtain ⟨c,hcG⟩:=exists_source_represented_group_conjugacy B hc Q₁ Q₂ a₁ a₂ hi₁
    hp₁ hp₂ hY h₁ hCore₁ Γ₂.val C₂
  exact (signedFibre_eq_source_integral Q₁.model.surface h₁ hCore₁ hi₁ R j f).symm.trans
    (signedFibre_conjugacy Γ₁ Γ₂ c hcG R j f)

/-- Actual absolute integrability on the original complete source quotient
is equivalent to actual integrability of the represented cut observable.
No finite measure or bounded-test assumption is used to disguise this step. -/
theorem source_represented_integrable_iff (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ) :
    Integrable (signedQuotientTupleSum (sourceGroup Q₁.model.surface h₁) R j
      (relativeCoreSubset Q₁.model.surface (sourceGroup Q₁.model.surface h₁) j)
      (relativeCoreSubset_invariant Q₁.model.surface h₁ hCore₁
        (sourceGroup Q₁.model.surface h₁) rfl j) f)
        (frameMeasure (sourceGroup Q₁.model.surface h₁)) ↔
      Integrable (signedFrameValue Γ₂ R j f) (frameMeasure Γ₂.val) := by
  obtain ⟨c,hcG⟩:=exists_source_represented_group_conjugacy B hc Q₁ Q₂ a₁ a₂ hi₁
    hp₁ hp₂ hY h₁ hCore₁ Γ₂.val C₂
  let T := frameMap (Γ₁).val Γ₂.val c hcG
  have he : MeasurableEmbedding T := (actualFrameEquiv (Γ₁).val Γ₂.val c hcG).measurableEmbedding
  have hmp := actual_frameMap_measurePreserving (Γ₁).val Γ₂.val c hcG
  have hi := hmp.integrable_comp_emb he (g:=signedFrameValue Γ₂ R j f)
  have hp : signedFrameValue Γ₂ R j f ∘ T=signedFrameValue Γ₁ R j f :=
    funext (signedFrameValue_conjugacy Γ₁ Γ₂ c hcG R j f)
  rw [hp] at hi
  have hsource : signedFrameValue Γ₁ R j f=
      signedQuotientTupleSum (sourceGroup Q₁.model.surface h₁) R j
        (relativeCoreSubset Q₁.model.surface (sourceGroup Q₁.model.surface h₁) j)
        (relativeCoreSubset_invariant Q₁.model.surface h₁ hCore₁
          (sourceGroup Q₁.model.surface h₁) rfl j) f :=
    funext (signedFrameValue_eq_source Q₁.model.surface h₁ hCore₁ hi₁ R j f)
  rw [hsource] at hi
  exact hi

/-- The SAME source NN fibre is literally the represented NN fibre, so this
also applies to the positive, negative and absolute parts of every Borel real
test. There is no normalization or extra physical-length box in this identity. -/
theorem source_represented_nonnegative_fibre (R : ℝ) (j : ℕ)
    (f : (Fin j→PSL2)→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ fr, quotientTupleSum (sourceGroup Q₁.model.surface h₁) R j
      (relativeCoreSubset Q₁.model.surface (sourceGroup Q₁.model.surface h₁) j)
      (relativeCoreSubset_invariant Q₁.model.surface h₁ hCore₁
        (sourceGroup Q₁.model.surface h₁) rfl j) f fr
        ∂frameMeasure (sourceGroup Q₁.model.surface h₁))=actualFibre R j f Γ₂ := by
  obtain ⟨c,hcG⟩:=exists_source_represented_group_conjugacy B hc Q₁ Q₂ a₁ a₂ hi₁
    hp₁ hp₂ hY h₁ hCore₁ Γ₂.val C₂
  exact (supportCoordinateFibre_eq_source_quotient_fibre Q₁.model.surface h₁ hCore₁
    hi₁ R j f hf).symm.trans (supportCoordinateFibre_conjugacy Γ₁ Γ₂ c hcG R j f hf)

end NormalPieces

/-- A real factory consumer: the first intrinsic piece is the actual
constructed finite-cut core of the original finite catalogue/network. Its
normal oriented projection and nonempty interior are PRODUCED by the existing
actual construction. Only the second piece's normal orientation/core source
and the SAME physical-image equation remain explicit. -/
theorem actualCorePiece_represented_signed_fibre
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
    (z : ℍ) (hz : B.surface.project z∈WP.External.ShortSupportingPieceGeometry.carrier B s)
    (N : WP.Critical.ShortConfiguration.EmbeddedNetwork.{u,0} B.surface.Point)
    [PreconnectedSpace N.support]
    (hN : N.support=WP.External.ShortSupportingPieceGeometry.carrier B s)
    (hNon : 2 ≤ s.card ∨ ∃γ∈s,¬SimpleTrace B γ) :
    let Q:=WP.V5.Stage1.CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
    ∀ (h₁ : DeckRegularity Q.model.surface)
      (hCore₁ : Q.model.surface.domain=CoreCover.coreDomain (sourceDeck Q.model.surface))
      (Q₂ : IntrinsicPiece B) (a₂ : PSL2)
      (_hp₂ : ∀w∈Q₂.model.surface.domain,
        Q₂.point (Q₂.model.surface.project w)=B.surface.project (a₂ • w))
      (_hY : Q.point '' intrinsicInterior Q.model=Q₂.point '' intrinsicInterior Q₂.model)
      (Γ₂ : CoreGroup) (_C₂ : CoreCoordinateRealization Q₂.model.surface Γ₂.val)
      (R : ℝ) (j : ℕ) (f : (Fin j→PSL2)→ℝ),
      (∫ fr, signedQuotientTupleSum (sourceGroup Q.model.surface h₁) R j
        (relativeCoreSubset Q.model.surface (sourceGroup Q.model.surface h₁) j)
        (relativeCoreSubset_invariant Q.model.surface h₁ hCore₁
          (sourceGroup Q.model.surface h₁) rfl j) f fr
          ∂frameMeasure (sourceGroup Q.model.surface h₁))=signedFibre Γ₂ R j f := by
  dsimp only
  intro h₁ hCore₁ Q₂ a₂ hp₂ hY Γ₂ C₂ R j f
  let Q:=WP.V5.Stage1.CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
  have hi : (interior Q.model.surface.domain).Nonempty := by
    refine ⟨z,?_⟩
    change z∈interior (WP.V5.Stage1.CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon).model.surface.domain
    rw [WP.V5.Stage1.CoreAmbientCut.actualCorePiece_domain]
    exact WP.V5.Stage1.CorePI1.actualCorePoint_interior B hc l s z hz N hN hNon
  have hp : ∀w∈Q.model.surface.domain,
      Q.point (Q.model.surface.project w)=B.surface.project ((1:PSL2) • w) := by
    intro w hw
    rw [one_smul]
    exact WP.V5.Stage1.CorePI1.actualPiecePoint_project B hc l s z hz N hN hNon w hw
  exact source_represented_signed_fibre B hc Q Q₂ 1 a₂ hi hp hp₂ hY h₁ hCore₁ Γ₂ C₂ R j f

end WP.V5.IntrinsicLift
