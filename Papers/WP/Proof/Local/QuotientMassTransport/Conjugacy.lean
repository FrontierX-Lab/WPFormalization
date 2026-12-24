import Papers.WP.Proof.Local.AreaRootedClasses.RootClassBorel
import Papers.WP.Proof.Local.FrameAreaTransport.Upright

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.QuotientMassTransport
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Statements
open WP.V5.Local.AreaRootedClasses WP.V5.Spectral.QuotientConjugacyProof

/-- The genuine whole-quotient point equivalence under the SAME frame change. -/
def reframePointEquiv (Γ : SurfaceGroup) (h : PSL2) :
    OrbitSurface Γ ≃ OrbitSurface (reframedSurface Γ h) :=
  conjugatePointEquiv Γ (reframedSurface Γ h) h⁻¹ (reframed_group_map Γ h)

@[simp] theorem reframePointEquiv_projection (Γ : SurfaceGroup) (h : PSL2) (z : ℍ) :
    reframePointEquiv Γ h (projection Γ z)=projection (reframedSurface Γ h) (h⁻¹ • z) := rfl

theorem reframePointEquiv_isometry (C : QuotientClassicalGeometry) (Γ : SurfaceGroup) (h : PSL2) :
    let _ := metricSpaceFromSpecification Γ (C.geometry Γ)
    let _ := metricSpaceFromSpecification (reframedSurface Γ h) (C.geometry _)
    Isometry (reframePointEquiv Γ h) := by
  let _ := metricSpaceFromSpecification Γ (C.geometry Γ)
  let _ := metricSpaceFromSpecification (reframedSurface Γ h) (C.geometry _)
  exact (conjugatePointIsometry Γ (reframedSurface Γ h) h⁻¹ (reframed_group_map Γ h)
    (C.geometry Γ) (C.geometry _)).isometry

theorem reframePointEquiv_measurePreserving (C : QuotientClassicalGeometry)
    (Γ : SurfaceGroup) (h : PSL2) :
    MeasurePreserving (reframePointEquiv Γ h) (area Γ) (area (reframedSurface Γ h)) :=
  conjugatePoint_measurePreserving Γ (reframedSurface Γ h) h⁻¹ (reframed_group_map Γ h)
    (C.geometry Γ) (C.geometry _)

/-- The literal isometry-invariance condition on the paper's nonnegative
TWO-point test. It contains no transport, averaging or law conclusion. -/
def IsometryInvariantPairTest (C : QuotientClassicalGeometry)
    (m : ∀ Γ : SurfaceGroup, OrbitSurface Γ → OrbitSurface Γ → ℝ≥0∞) : Prop :=
  ∀ (Γ Δ : SurfaceGroup),
    let _ := metricSpaceFromSpecification Γ (C.geometry Γ)
    let _ := metricSpaceFromSpecification Δ (C.geometry Δ)
    ∀ e : OrbitSurface Γ ≃ᵢ OrbitSurface Δ,
      MeasurePreserving e (area Γ) (area Δ) →
      ∀ p q : OrbitSurface Γ, m Δ (e p) (e q)=m Γ p q

/-- BOTH marked points are transported by the actual full metric/area map. -/
theorem pair_test_reframe (C : QuotientClassicalGeometry)
    (m : ∀ Γ : SurfaceGroup, OrbitSurface Γ → OrbitSurface Γ → ℝ≥0∞)
    (hm : IsometryInvariantPairTest C m) (Γ : SurfaceGroup) (h : PSL2)
    (p q : OrbitSurface Γ) :
    m (reframedSurface Γ h) (reframePointEquiv Γ h p) (reframePointEquiv Γ h q)=m Γ p q := by
  let _ := metricSpaceFromSpecification Γ (C.geometry Γ)
  let _ := metricSpaceFromSpecification (reframedSurface Γ h) (C.geometry _)
  let e : OrbitSurface Γ ≃ᵢ OrbitSurface (reframedSurface Γ h) :=
    { reframePointEquiv Γ h with isometry_toFun := reframePointEquiv_isometry C Γ h }
  exact hm Γ (reframedSurface Γ h) e (reframePointEquiv_measurePreserving C Γ h) p q

end WP.V5.Local.QuotientMassTransport
