import Papers.WP.Proof.Geometry.ActualCuspPhysicalArea.Pieces
import Papers.WP.Proof.Geometry.UnitCuspGeometry

/-! Exact physical-height integration on subsets of the actual unit period. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel HyperbolicMargulis HyperbolicModel.Axial.AxisClassification
open WP.V5.Spectral.CuspPhysicalArea

variable (Γ : Subgroup SL(2, ℝ))

def actualUnitCuspHeightProjection (P : SL(2, ℝ)) (p : ℝ × ℝ) : OrbitSurface Γ :=
  OrbitSurface.projection Γ (P • physicalPoint 0 p)

def actualUnitCuspHeightRegion (P : SL(2, ℝ)) (s : Set ℝ) : Set (OrbitSurface Γ) :=
  actualUnitCuspHeightProjection Γ P '' (Ico 0 1 ×ˢ s)

theorem physicalPoint_height_re_im (p : ℝ × ℝ) (hp : 0 < p.2) :
    (physicalPoint 0 p).re = p.1 ∧ (physicalPoint 0 p).im = p.2 := by
  have hc := physicalPoint_coe 0 p (by simpa only [zero_add] using hp)
  exact ⟨by simpa [planeShift] using congrArg Complex.re hc,
    by simpa [planeShift] using congrArg Complex.im hc⟩

theorem actualUnitCuspHeightRegion_Ioi (P : SL(2, ℝ)) (a : ℝ) (ha : 0 < a) :
    actualUnitCuspHeightRegion Γ P (Ioi a) =
      OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 a) := by
  have h : physicalPoint 0 '' (Ico 0 1 ×ˢ Ioi a) = horoballStrip 1 a := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hh := physicalPoint_height_re_im p (ha.trans hp.2)
      exact ⟨hh.1 ▸ hp.1, hh.2 ▸ hp.2⟩
    · intro hz
      refine ⟨(z.re, z.im), hz, ?_⟩
      have hh := physicalPoint_height_re_im (z.re, z.im) z.im_pos
      exact UpperHalfPlane.ext_re_im hh.1 hh.2
  change (fun p : ℝ × ℝ => OrbitSurface.projection Γ (P • physicalPoint 0 p)) ''
    (Ico (0 : ℝ) 1 ×ˢ Ioi a) = _
  rw [← h]
  simp only [image_image]

theorem measurable_actualUnitCuspHeightProjection (P : SL(2, ℝ)) :
    Measurable (actualUnitCuspHeightProjection Γ P) :=
  (OrbitSurface.measurable_projection Γ).comp
    ((Homeomorph.smul P : ℍ ≃ₜ ℍ).continuous.measurable.comp (physicalPoint_measurable 0))

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
  (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)

include hγ hFrame

/-- Every Borel piece in the period has the original (y^{-2},dx,dy) area. -/
theorem area_image_actualUnitCuspHeightProjection {D : Set (ℝ × ℝ)}
    (hD : MeasurableSet D) (hSub : D ⊆ Ico 0 1 ×ˢ Ioi 1) :
    OrbitSurface.area Γ (actualUnitCuspHeightProjection Γ P '' D) =
      ∫⁻ p in D, ENNReal.ofReal (1 / p.2 ^ 2) := by
  let m (p : ℝ × ℝ) := P • physicalPoint 0 p
  have hpos (p : ℝ × ℝ) (hp : p ∈ D) : 0 < 0 + p.2 := by
    simpa only [zero_add] using zero_lt_one.trans (hSub hp).2
  have hm : MeasurableSet (m '' D) := by
    rw [show m '' D = (fun z : ℍ => P • z) '' (physicalPoint 0 '' D) from (image_image _ _ _).symm]
    exact (Homeomorph.smul P : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr
      (physicalPoint_image_measurable 0 hD hpos)
  have hJ : m '' D ⊆ (fun z : ℍ => P • z) '' horoballStrip 1 1 := by
    rintro _ ⟨p, hp, rfl⟩
    have hh := physicalPoint_height_re_im p (zero_lt_one.trans (hSub hp).2)
    exact ⟨physicalPoint 0 p, ⟨hh.1 ▸ (hSub hp).1, hh.2 ▸ (hSub hp).2⟩, rfl⟩
  have hInj := (actual_unit_cusp_period_injective Γ P γ hγ hFrame).mono hJ
  rw [show actualUnitCuspHeightProjection Γ P '' D = OrbitSurface.projection Γ '' (m '' D)
    from (image_image (OrbitSurface.projection Γ) m D).symm, OrbitSurface.area_image Γ hm hInj]
  simpa only [zero_add] using volume_image_framedPoint P 0 hD hpos

/-- Change of variables on an arbitrary vertical portion of the same unit cusp. -/
theorem actualUnitCuspHeight_measurePreserving {s : Set ℝ}
    (hs : MeasurableSet s) (hSub : s ⊆ Ioi 1) :
    MeasurePreserving (actualUnitCuspHeightProjection Γ P)
      ((volume.withDensity (fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.2 ^ 2))).restrict
        (Ico (0 : ℝ) 1 ×ˢ s))
      ((OrbitSurface.area Γ).restrict (actualUnitCuspHeightRegion Γ P s)) := by
  let F := actualUnitCuspHeightProjection Γ P
  let D := Ico (0 : ℝ) 1 ×ˢ s
  have hF := measurable_actualUnitCuspHeightProjection Γ P
  have hD : MeasurableSet D := measurableSet_Ico.prod hs
  refine ⟨hF, Measure.ext fun t ht => ?_⟩
  rw [Measure.map_apply hF ht, Measure.restrict_apply (hF ht),
    withDensity_apply _ ((hF ht).inter hD), Measure.restrict_apply ht]
  change (∫⁻ p in F ⁻¹' t ∩ D, ENNReal.ofReal (1 / p.2 ^ 2)) =
    OrbitSurface.area Γ (t ∩ (F '' D))
  rw [← area_image_actualUnitCuspHeightProjection Γ P γ hγ hFrame ((hF ht).inter hD)
    (fun _ hp => ⟨hp.2.1, hSub hp.2.2⟩), image_preimage_inter]

/-- Integrals of arbitrary Borel nonnegative densities use the genuine physical height. -/
theorem actualUnitCuspHeight_lintegral {s : Set ℝ} (hs : MeasurableSet s) (hSub : s ⊆ Ioi 1)
    (F : OrbitSurface Γ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q in actualUnitCuspHeightRegion Γ P s, F q ∂OrbitSurface.area Γ) =
      ∫⁻ p in Ico (0 : ℝ) 1 ×ˢ s, ENNReal.ofReal (1 / p.2 ^ 2) *
        F (actualUnitCuspHeightProjection Γ P p) := by
  have hEq := (actualUnitCuspHeight_measurePreserving Γ P γ hγ hFrame hs hSub).lintegral_comp hF
  have hWeight : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.2 ^ 2)) := by fun_prop
  exact hEq.symm.trans (setLIntegral_withDensity_eq_setLIntegral_mul (volume : Measure (ℝ × ℝ))
    hWeight (hF.comp (measurable_actualUnitCuspHeightProjection Γ P)) (measurableSet_Ico.prod hs))

end WP.Geometry.HyperbolicCusps
