import Papers.WP.Proof.External.Classical.ActualLineTrivializationCutoff

/-! Modify an actual line connection by a chart-compatible cutoff, retaining
the prescribed frame transformation. -/

noncomputable section
set_option autoImplicit false
open ContinuousAlternatingMap Filter
open scoped ContDiff Topology
namespace WP.Geometry.Cohomology.LineTrivializationCutoff

variable {I A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : OpenSmoothChartArrows I A E} {L : OpenComplexLineFrames C}
    (P : LineTrivializationCutoff L) (D : OpenComplexLineConnection C L)

def flatten : OpenComplexLineConnection C L where
  localForm i x := (1 - P.weight i x) • D.localForm i x +
    P.weight i x • complexLineGaugeForm (P.scalar i) x
  smooth i := ((contDiffOn_const.sub (P.regular i)).smul (D.smooth i)).add
    (contDiffOn_weightedComplexLineGaugeForm (P.isOpen i) (P.regular i)
      (P.smooth i) (P.nonzero i) (P.supported i))
  changeLocal a x hx := by
    let f : (E [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℂ) :=
      compContinuousLinearMapCLM (fderiv ℝ (C.arrow a) x)
    let y := C.arrow a x
    change _ = f ((1 - P.weight _ y) • D.localForm _ y +
      P.weight _ y • complexLineGaugeForm (P.scalar _) y) + _
    dsimp only [y]
    rw [← P.agrees a x hx]
    by_cases h : P.weight (C.source a) x = 0
    · simp only [h, sub_zero, one_smul, zero_smul, add_zero]
      exact D.changeLocal a x hx
    rw [D.changeLocal a x hx, P.gauge_change a hx h, smul_add, smul_add, add_add_add_comm,
      ← add_smul, sub_add_cancel, one_smul, map_add, map_smul, map_smul]
    rfl

theorem curvature_flatten {i : I} {x : E} (hx : x ∈ C.chart i)
    (h : P.weight i =ᶠ[𝓝 x] 1) : (P.flatten D).curvature.val i x = 0 := by
  have hu := P.mem_of_ne hx (by rw [h.eq_of_nhds]; exact one_ne_zero)
  have he : (P.flatten D).localForm i =ᶠ[𝓝 x] complexLineGaugeForm (P.scalar i) := by
    filter_upwards [h] with y hy
    change P.weight i y = 1 at hy
    simp only [flatten, hy, sub_self, zero_smul, one_smul, zero_add]
  rw [(P.flatten D).curvature_apply i hx, realLineChernForm, he.extDeriv_eq,
    extDeriv_complexLineGaugeForm_eq_zero _ (((P.smooth i).contDiffAt
      ((P.isOpen i).mem_nhds hu)).of_le (by simp)) (P.nonzero i x hu)]
  exact map_zero (ContinuousLinearMap.compContinuousAlternatingMapCLM
    ℝ E ℂ ℝ (Fin 2) realChernCoefficient)

end WP.Geometry.Cohomology.LineTrivializationCutoff
