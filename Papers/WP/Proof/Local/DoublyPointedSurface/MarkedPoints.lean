import Papers.WP.Proof.Local.DoublyPointedSurface.ClassTransport
import Mathlib.MeasureTheory.Measure.Sub

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.DoubleSurface
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.MeasuredGeometry
open WP.V5.Local.QuotientMassTransport

/-- Actual hyperbolic quotient area has NO point masses, directly from its
fixed singleton chart formula; no full-support or finite-area premise. -/
theorem actual_area_singleton_zero (C : QuotientClassicalGeometry)
    (Γ : SurfaceGroup) (q : OrbitSurface Γ) : area Γ {q}=0 := by
  obtain ⟨z,rfl⟩ := projection_surjective Γ q
  have h := (C.geometry Γ).2.2.2.2.2.2.2 {z} (measurableSet_singleton z)
    (Set.injOn_singleton (projection Γ) z)
  have hz : (volume : Measure ℍ) {z}=0 := by
    rw [UpperHalfPlane.volume_eq_lintegral,Set.image_singleton]
    simp
  have hq : area Γ {projection Γ z}=(volume : Measure ℍ) {z} := by
    simpa only [Set.image_singleton] using h
  exact hq.trans hz

/-- The first mark is the original root p; the SECOND mark is encoded by a
single unit atom added to the original area. This tagged measure is only
class-encoding data; physical integrals continue to use area Gamma. -/
def addPointMark (X : ProperPointedMeasured) (q : X) : ProperPointedMeasured := by
  let μ : Measure X := X.measure+Measure.dirac q
  have hμ : IsLocallyFiniteMeasure μ := by
    constructor
    intro x
    obtain ⟨s,hs,hfin⟩ := X.measure.finiteAt_nhds x
    refine ⟨s,hs,?_⟩
    change (X.measure+Measure.dirac q) s<∞
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hfin,measure_lt_top (Measure.dirac q) s⟩
  exact { X with measure:=μ,locallyFinite:=hμ }

def markedPointed (C : QuotientClassicalGeometry) (Γ : SurfaceGroup)
    (p q : OrbitSurface Γ) : ProperPointedMeasured :=
  addPointMark (quotientPointedAt C Γ p) q

def markedClass (C : QuotientClassicalGeometry) (Γ : SurfaceGroup)
    (p q : OrbitSurface Γ) : ProperGHP := toProperGHP (markedPointed C Γ p q)

/-- Natural two-marked actual hyperbolic classes inside the EXISTING measured
GHP Borel space. Isometry faithfulness is proved separately. -/
def DoublyHyperbolicClass (C : QuotientClassicalGeometry) :=
  {x : ProperGHP // ∃ (Γ : SurfaceGroup) (p q : OrbitSurface Γ), markedClass C Γ p q=x}

instance (C : QuotientClassicalGeometry) : MeasurableSpace (DoublyHyperbolicClass C) :=
  inferInstanceAs (MeasurableSpace {x : ProperGHP //
    ∃ (Γ : SurfaceGroup) (p q : OrbitSurface Γ), markedClass C Γ p q=x})

def toDoublyClass (C : QuotientClassicalGeometry) (Γ : SurfaceGroup) (p q : OrbitSurface Γ) :
    DoublyHyperbolicClass C := ⟨markedClass C Γ p q,Γ,p,q,rfl⟩

theorem markedClass_isometry (C : QuotientClassicalGeometry) (Γ Δ : SurfaceGroup) :
    let _ := metricSpaceFromSpecification Γ (C.geometry Γ)
    let _ := metricSpaceFromSpecification Δ (C.geometry Δ)
    ∀ (e : OrbitSurface Γ ≃ᵢ OrbitSurface Δ),
      MeasurePreserving e (area Γ) (area Δ) → ∀ p q : OrbitSurface Γ,
      markedClass C Δ (e p) (e q)=markedClass C Γ p q := by
  dsimp only
  let _ := metricSpaceFromSpecification Γ (C.geometry Γ)
  let _ := metricSpaceFromSpecification Δ (C.geometry Δ)
  intro e he p q
  apply Eq.symm
  apply Quot.sound
  refine ⟨e,rfl,?_⟩
  change (area Γ+Measure.dirac q).map e=area Δ+Measure.dirac (e q)
  rw [Measure.map_add _ _ he.measurable,he.map_eq,Measure.map_dirac' he.measurable]

end WP.V5.Local.DoubleSurface
