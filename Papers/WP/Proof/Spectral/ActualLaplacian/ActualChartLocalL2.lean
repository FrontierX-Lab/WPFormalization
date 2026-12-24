import Papers.WP.Proof.Geometry.ActualFilledWeightArea.UpperPlane
import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.DeckGerm
import Papers.WP.Proof.Spectral.ActualQuotientPDE

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ComplexConjugate ENNReal

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel
open WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledWeightArea

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]


/-- Chart area is the same quotient measure pulled back through the original
chart inverse, on each measurable piece of its actual target. -/
theorem old_chart_inverse_measurePreserving
    (p : ActualPDE.Surface Γ) {K : Set ℂ} (hK : MeasurableSet K)
    (hsub : K ⊆ (chartAt ℂ p).target) :
    MeasurePreserving (chartAt ℂ p).symm
      ((volume.restrict K).withDensity (fun z : ℂ => ENNReal.ofReal (1 / z.im ^ 2)))
      ((ActualPDE.surfaceArea Γ).restrict ((chartAt ℂ p).symm '' K)) := by
  let e := chartAt ℂ p
  let π := OrbitSurface.projection Γ
  let A := ((↑) : ℍ → ℂ) ⁻¹' K
  let ρ (z : ℂ) := ENNReal.ofReal (1 / z.im ^ 2)
  let ν := (volume.restrict K).withDensity ρ
  have heMeas : Measurable e.symm := by
    change Measurable (fun z => e.symm z)
    simp only [e, oldChart_inverse]
    exact (OrbitSurface.measurable_projection Γ).comp original_ofComplex_measurable
  have hA := UpperHalfPlane.measurable_coe hK
  have hInv (z : ℍ) : e.symm (z : ℂ) = π z := by
    simp [e, π, oldChart_inverse, UpperHalfPlane.ofComplex_apply]
  have hInj : InjOn π A := by
    intro z hz w hw hEq
    apply UpperHalfPlane.ext
    exact e.symm.injOn (hsub hz) (hsub hw) ((hInv z).trans (hEq.trans (hInv w).symm))
  have hKUpper : K ⊆ {z : ℂ | 0 < z.im} := fun z hz => oldChart_target_im Γ p z (hsub hz)
  have hMap : Measure.map ((↑) : ℍ → ℂ) (volume.restrict A) = ν := by
    have h := (show MeasurePreserving ((↑) : ℍ → ℂ) volume
        ((volume.withDensity ρ).restrict {z : ℂ | 0 < z.im}) from
      ⟨UpperHalfPlane.measurable_coe, original_upperplane_area_map⟩).restrict_preimage hK
    have hEq := h.map_eq
    rw [Measure.restrict_restrict hK, inter_eq_left.mpr hKUpper, restrict_withDensity hK] at hEq
    exact hEq
  have hImage : π '' A = e.symm '' K := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(z : ℂ), hz, hInv z⟩
    · rintro ⟨z, hz, rfl⟩
      let w : ℍ := ⟨z, hKUpper hz⟩
      exact ⟨w, hz, (hInv w).symm⟩
  have hπ := OrbitSurface.measurePreserving_projection_area_restrict Γ hA hInj
  refine ⟨heMeas, ?_⟩
  change Measure.map e.symm ν = (ActualPDE.surfaceArea Γ).restrict (e.symm '' K)
  rw [← hMap, Measure.map_map heMeas UpperHalfPlane.measurable_coe]
  have hComp : e.symm ∘ ((↑) : ℍ → ℂ) = π := funext hInv
  rw [hComp, ← hImage]
  exact hπ.map_eq

/-- An arbitrary original quotient L² class is Euclidean L² on every compact
subset of an original coordinate chart. The measure comparison uses the
actual quotient projection and the literal Poincaré density. -/
theorem chart_compact_pullback_memLp
    (p : ActualPDE.Surface Γ) (f : ActualPDE.L2Space Γ)
    {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ (chartAt ℂ p).target) :
    MemLp (fun z => conj (f ((chartAt ℂ p).symm z))) 2 (volume.restrict K) := by
  let e := chartAt ℂ p
  let u (z : ℂ) := conj (f (e.symm z))
  let ρ (z : ℂ) := ENNReal.ofReal (1 / z.im ^ 2)
  let ν := (volume.restrict K).withDensity ρ
  have hρ : Measurable ρ := by dsimp only [ρ]; fun_prop
  have hKMeas := hK.isClosed.measurableSet
  have hKUpper : K ⊆ {z : ℂ | 0 < z.im} := fun z hz => oldChart_target_im Γ p z (hsub hz)
  have hf : MemLp (fun x => conj (f x)) 2 (ActualPDE.surfaceArea Γ) := by
    apply (Lp.memLp f).of_le (Complex.continuous_conj.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f))
    exact ae_of_all _ (fun _ => by simp)
  have hUν : MemLp u 2 ν := (hf.mono_measure Measure.restrict_le_self).comp_measurePreserving
    (old_chart_inverse_measurePreserving Γ p hKMeas hsub)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn Complex.continuous_im.continuousOn
  let B := max 1 M
  have hDom : volume.restrict K ≤ ENNReal.ofReal (B ^ 2) • ν := by
    dsimp only [ν]
    rw [← withDensity_smul _ hρ]
    conv_lhs => rw [← one_smul ℝ≥0∞ (volume.restrict K), ← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hKMeas] with z hz
    have hPos := hKUpper hz
    have hBound : z.im ≤ B := by
      have h := (hM z hz).trans (le_max_right (1 : ℝ) M)
      rwa [Real.norm_eq_abs, abs_of_pos hPos] at h
    have hP : 1 ≤ B ^ 2 * (1 / z.im ^ 2) := by
      rw [mul_one_div, le_div_iff₀ (sq_pos_of_pos hPos), one_mul]
      exact pow_le_pow_left₀ hPos.le hBound 2
    change 1 ≤ ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (1 / z.im ^ 2)
    rw [← ENNReal.ofReal_mul (sq_nonneg B), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hP
  exact hUν.of_measure_le_smul ENNReal.ofReal_ne_top hDom

end WP.V5.Task2.CriticalMoving.ActualOperator
