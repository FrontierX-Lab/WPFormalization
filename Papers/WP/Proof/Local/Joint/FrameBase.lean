import Papers.WP.Proof.Local.Joint.SourceBundle

/-! Compatibility of the actual frame quotient, point quotient and area root.
The laws below use the same canonical deck group and the same physical area.
No unproved Haar invariance or moduli-family kernel measurability is inferred. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory Topology
namespace WP.V5.Local.Joint
open WP.V5.Local WP.V5.Local.Representation WP.External
open WP.External.HyperbolicPacking

/-- The actual bundle projection Γ\PSL₂ → Γ\ℍ, on covering frames g ↦ g I. -/
def frameBase (Γ : SurfaceGroup) : FrameBundle Γ → OrbitSurface Γ :=
  Quotient.lift (fun g : PSL2 => projection Γ (g • UpperHalfPlane.I)) (by
    intro g h hgh
    obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp hgh
    rw [← ha]
    change projection Γ (((a : PSL2) * h) • UpperHalfPlane.I) = _
    rw [mul_smul]
    exact projection_smul Γ a (h • UpperHalfPlane.I))

@[simp] theorem frameBase_projection (Γ : SurfaceGroup) (g : PSL2) :
    frameBase Γ (frameProjection Γ g) = projection Γ (g • UpperHalfPlane.I) := rfl

@[fun_prop] theorem continuous_frameBase (Γ : SurfaceGroup) : Continuous (frameBase Γ) := by
  have hq : IsOpenQuotientMap (frameProjection Γ) := MulAction.isOpenQuotientMap_quotientMk
  apply hq.continuous_comp_iff.mp
  change Continuous (fun g : PSL2 => projection Γ (g • UpperHalfPlane.I))
  exact (continuous_projection Γ).comp (continuous_id.smul continuous_const)

@[fun_prop] theorem measurable_frameBase (Γ : SurfaceGroup) : Measurable (frameBase Γ) :=
  (continuous_frameBase Γ).measurable

@[simp] theorem frameBase_modelFrame (Γ : SurfaceGroup) (p : ℍ × ℝ) :
    frameBase Γ (frameProjection Γ (modelFrame p)) = projection Γ p.1 := by
  rw [frameBase_projection, modelFrame_smul_I]

/-- Before normalization, disintegrating the fixed frame-coordinate formula
has exactly the fixed physical quotient-area marginal. -/
theorem frameBase_map_frameMeasure (Γ : SurfaceGroup) :
    (frameMeasure Γ).map (frameBase Γ) = area Γ := by
  let := rotationAngleLaw_isProbability
  rw [frameMeasure, Measure.map_map (measurable_frameBase Γ)
    ((continuous_frameProjection Γ).comp continuous_modelFrame).measurable]
  have he : frameBase Γ ∘ (frameProjection Γ ∘ modelFrame) = projection Γ ∘ Prod.fst := by
    funext p
    exact frameBase_modelFrame Γ p
  rw [he, ← Measure.map_map (measurable_projection Γ) measurable_fst]
  rw [frameCoordinateMeasure, Measure.map_fst_prod, measure_univ, one_smul]
  rfl

theorem frameBase_measurePreserving (Γ : SurfaceGroup) :
    MeasurePreserving (frameBase Γ) (frameMeasure Γ) (area Γ) :=
  ⟨measurable_frameBase Γ, frameBase_map_frameMeasure Γ⟩

/-- The normalized frame measure roots by this very same area law. -/
theorem frameBase_map_normalized (Γ : SurfaceGroup) :
    (normalizedFrameMeasure Γ).map (frameBase Γ) = areaRootLaw Γ := by
  rw [normalizedFrameMeasure, Measure.map_smul _ (measurable_frameBase Γ).aemeasurable,
    frameBase_map_frameMeasure]
  rfl

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

namespace SourceBundle
variable (B : SourceBundle A hcomplete)

/-- The frame projects to exactly the original ambient point in A. -/
theorem frameBase_source_point (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) (p : ℍ × ℝ) :
    let := metricSpaceFromSpecification (B.group g n hs X) (B.geometry g n hs X)
    B.pointIsometry g n hs X ((A.model g n X).surface.project p.1) =
      frameBase (B.group g n hs X)
        (frameProjection (B.group g n hs X) (modelFrame p)) := by
  rw [frameBase_modelFrame]
  exact B.pointIsometry_projection g n hs X p.1

def sourceAreaRootLaw (_B : SourceBundle A hcomplete) (g n : ℕ)
    (X : G.Moduli g n (fun _ => 0)) :
    Measure (A.model g n X).surface.Point :=
  ((A.model g n X).surface.area univ)⁻¹ • (A.model g n X).surface.area

theorem sourceAreaRootLaw_map (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) :
    let := metricSpaceFromSpecification (B.group g n hs X) (B.geometry g n hs X)
    (B.sourceAreaRootLaw g n X).map (B.pointIsometry g n hs X) =
      areaRootLaw (B.group g n hs X) := by
  have ha := B.areaCompatibility g n hs X
  change MeasurePreserving (B.pointIsometry g n hs X) _ _ at ha
  rw [sourceAreaRootLaw, Measure.map_smul _ ha.measurable.aemeasurable, ha.map_eq, ← B.area_eq_source]
  rfl

end SourceBundle
end WP.V5.Local.Joint
