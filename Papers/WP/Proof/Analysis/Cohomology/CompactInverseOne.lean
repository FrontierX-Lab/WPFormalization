import Papers.WP.Proof.Analysis.Cohomology.PlanePrimitive
import Papers.WP.Proof.Geometry.ProjectiveChartDerivative

/-! A compactly supported smooth one-form in the finite plane extends smoothly
through the other coordinate origin by its actual inversion pullback. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveH2Construction
open SmoothForms ProjectiveWedge ProjectivePoincare ContinuousAlternatingMap Filter Set Metric
open scoped ContDiff Topology

 def inverseDerivative (z : ℂ) : ℂ →L[ℝ] ℂ := -(z ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℂ

 def inverseOneValue (a : smoothForms ℂ ℂ 1) (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℂ) (0 : Fin 1)
    ((linearOne a z⁻¹).comp (inverseDerivative z))

 theorem inverseOneValue_pullback (a : smoothForms ℂ ℂ 1) (z : ℂ) :
    inverseOneValue a z = (a.val z⁻¹).compContinuousLinearMap (inverseDerivative z) := by
  apply ContinuousAlternatingMap.ext
  intro v
  change a.val z⁻¹ (fun _ => inverseDerivative z (v 0)) = a.val z⁻¹ (fun k => inverseDerivative z (v k))
  congr 1
  funext k
  fin_cases k
  rfl

@[simp] theorem inverseOneValue_zero (a : smoothForms ℂ ℂ 1) : inverseOneValue a 0 = 0 := by
  have hL : inverseDerivative 0 = 0 := by simp [inverseDerivative]
  unfold inverseOneValue
  rw [hL, ContinuousLinearMap.comp_zero]
  exact _root_.map_zero (ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℂ) (0 : Fin 1))

 theorem inverseOneValue_smoothAt (a : smoothForms ℂ ℂ 1) (z : ℂ) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (inverseOneValue a) z := by
  have hL : ContDiffAt ℝ ∞ inverseDerivative z :=
    ((contDiffAt_id.pow 2).inv (pow_ne_zero 2 hz)).neg.smul contDiffAt_const
  exact (ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℂ) (0 : Fin 1)).toContinuousLinearEquiv.contDiff.contDiffAt.comp z
    (((linearOne_smooth a).contDiffAt.comp z (contDiffAt_id.inv hz)).clm_comp hL)

 theorem inverseOneValue_eventually_zero (a : smoothForms ℂ ℂ 1) (ha : HasCompactSupport a.val) :
    inverseOneValue a =ᶠ[𝓝 (0 : ℂ)] 0 := by
  obtain ⟨R, hRpos, hR⟩ := ha.isBounded.exists_pos_norm_le
  have heps : 0 < (R + 1)⁻¹ := inv_pos.mpr (by linarith)
  filter_upwards [ball_mem_nhds (0 : ℂ) heps] with z hz
  by_cases hz0 : z = 0
  · subst z
    exact inverseOneValue_zero a
  · have hzsmall : ‖z‖ < (R + 1)⁻¹ := by simpa only [mem_ball_zero_iff] using hz
    have hfar : R < ‖z⁻¹‖ := by
      rw [norm_inv]
      have hh' : R + 1 < ‖z‖⁻¹ := by
        have hh := (inv_lt_inv₀ (inv_pos.mpr (by linarith : 0 < R + 1))
          (norm_pos_iff.mpr hz0)).mpr hzsmall
        simpa only [inv_inv] using hh
      linarith
    have he : a.val z⁻¹ = 0 := by
      by_contra hn
      have hb := hR z⁻¹ (subset_tsupport a.val (by exact hn))
      exact (not_le_of_gt hfar) hb
    rw [inverseOneValue_pullback, he]
    exact _root_.map_zero (ContinuousAlternatingMap.compContinuousLinearMapCLM (inverseDerivative z))

 def inverseOneForm (a : smoothForms ℂ ℂ 1) (ha : HasCompactSupport a.val) : smoothForms ℂ ℂ 1 :=
  ⟨inverseOneValue a, by
    change ContDiff ℝ ∞ (inverseOneValue a)
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · subst z
      exact contDiffAt_const.congr_of_eventuallyEq (inverseOneValue_eventually_zero a ha)
    · exact inverseOneValue_smoothAt a z hz⟩

end WP.Geometry.ProjectiveH2Construction
