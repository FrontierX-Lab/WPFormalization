import Papers.WP.Proof.Geometry.ActualFilledWeightArea.UpperPlane
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.ActualEnergyTargets
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! The original hyperbolic volume multiplied by the literal square height
pushes forward to Lebesgue measure on the original open real-coordinate plane. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal UpperHalfPlane

namespace WP.V5.Spectral.OriginalWeakForm

open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.FilledWeightArea

/-- The literal coordinates used by the declared weak form. -/
def planeCoordinates (z : ℍ) : Plane := (z.re, z.im)

def heightSquared (z : ℍ) : ℝ≥0∞ := ENNReal.ofReal (z.im ^ 2)

theorem measurable_heightSquared : Measurable heightSquared := by
  unfold heightSquared
  fun_prop

theorem measurableEmbedding_planeCoordinates : MeasurableEmbedding planeCoordinates :=
  Complex.measurableEquivRealProd.measurableEmbedding.comp UpperHalfPlane.measurableEmbedding_coe

@[simp]
theorem range_planeCoordinates : range planeCoordinates = upperPlane := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact z.im_pos
  · intro hp
    exact ⟨⟨⟨p.1, p.2⟩, hp⟩, Prod.eta p⟩

theorem measurePreserving_planeCoordinates :
    MeasurePreserving planeCoordinates ((volume : Measure ℍ).withDensity heightSquared)
      (volume.restrict upperPlane) := by
  let e := Complex.measurableEquivRealProd
  let U : Set ℂ := {z | 0 < z.im}
  let ρ (z : ℂ) := ENNReal.ofReal (1 / z.im ^ 2)
  let η (z : ℂ) := ENNReal.ofReal (z.im ^ 2)
  have hU : MeasurableSet U := (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hρ : Measurable ρ := by unfold ρ; fun_prop
  have hη : Measurable η := by unfold η; fun_prop
  have hMap : Measure.map ((↑) : ℍ → ℂ) ((volume : Measure ℍ).withDensity heightSquared) =
      (volume : Measure ℂ).restrict U := by
    rw [show heightSquared = η ∘ ((↑) : ℍ → ℂ) from rfl,
      map_density_comp _ _ UpperHalfPlane.measurable_coe _ hη,
      original_upperplane_area_map, restrict_withDensity hU, ← withDensity_mul _ hρ hη]
    trans ((volume : Measure ℂ).restrict U).withDensity 1
    · apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem hU] with z hz
      have hPos : 0 < z.im := hz
      change ENNReal.ofReal (1 / z.im ^ 2) * ENNReal.ofReal (z.im ^ 2) = 1
      rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / z.im ^ 2)]
      simp [hPos.ne']
    · exact withDensity_one
  refine ⟨measurableEmbedding_planeCoordinates.measurable, ?_⟩
  change Measure.map (e ∘ ((↑) : ℍ → ℂ)) _ = _
  rw [← Measure.map_map e.measurable UpperHalfPlane.measurable_coe, hMap]
  change Measure.map (⇑e) ((volume : Measure ℂ).restrict (e ⁻¹' upperPlane)) = _
  have hUP : MeasurableSet upperPlane := (isOpen_lt continuous_const continuous_snd).measurableSet
  rw [← Measure.restrict_map e.measurable hUP, Complex.volume_preserving_equiv_real_prod.map_eq]

/-- Almost-everywhere statements in the upper half-plane transport to the
real coordinates of the weak-gradient predicate. -/
theorem ae_planeCoordinates {P : Plane → Prop}
    (h : ∀ᵐ z : ℍ ∂volume, P (planeCoordinates z)) :
    ∀ᵐ p ∂volume.restrict upperPlane, P p := by
  rw [← measurePreserving_planeCoordinates.map_eq, measurableEmbedding_planeCoordinates.ae_map_iff]
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- On each bounded measurable plane piece, a nonnegative function is
integrated against the same literal `y²`-weighted hyperbolic measure. -/
theorem lintegral_planeCoordinates (K : Set Plane) (hK : MeasurableSet K)
    (f : Plane → ℝ≥0∞) (hf : Measurable f) (hKU : K ⊆ upperPlane) :
    (∫⁻ p in K, f p) = ∫⁻ z in planeCoordinates ⁻¹' K, heightSquared z * f (planeCoordinates z) := by
  let μ := (volume : Measure ℍ).withDensity heightSquared
  let E := planeCoordinates
  have h := measurePreserving_planeCoordinates
  have hMap : Measure.map E (μ.restrict (E ⁻¹' K)) = volume.restrict K := by
    change Measure.map planeCoordinates (μ.restrict (planeCoordinates ⁻¹' K)) = _
    rw [← Measure.restrict_map h.measurable hK, h.map_eq, Measure.restrict_restrict hK,
      Set.inter_eq_left.mpr hKU]
  rw [← hMap, lintegral_map hf h.measurable]
  change (∫⁻ z in E ⁻¹' K, (f ∘ E) z ∂μ) = _
  exact setLIntegral_withDensity_eq_setLIntegral_mul _ measurable_heightSquared
    (hf.comp h.measurable) (h.measurable hK)

end WP.V5.Spectral.OriginalWeakForm
