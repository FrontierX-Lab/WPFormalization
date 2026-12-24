import Papers.WP.Proof.Analysis.Cohomology.ActualComplexLineChernOverlap
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasDeRham

/-! The normalized real curvature of local connection forms defines a
closed form on the atlas whenever the connection has the line-frame law. -/

noncomputable section
set_option autoImplicit false

open ContinuousAlternatingMap Filter
open scoped ContDiff Topology

namespace WP.Geometry.Cohomology

variable {ι A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real curvature uses the same `i/(2π)` normalization as the original
complex curvature representative. -/
theorem realChernCoefficient_apply (z : ℂ) :
    realChernCoefficient z = ((Complex.I / (2 * (Real.pi : ℂ))) * z).re := by
  let r : ℝ := 2 * Real.pi
  have hr : (r : ℂ) = 2 * (Real.pi : ℂ) := by simp [r]
  have hInv : ((r⁻¹ : ℝ) : ℂ) = (r : ℂ)⁻¹ := map_inv₀ Complex.ofRealHom r
  rw [← hr, div_eq_mul_inv, mul_comm Complex.I, ← hInv, mul_assoc,
    Complex.re_ofReal_mul, Complex.I_mul_re]
  change -r⁻¹ * z.im = r⁻¹ * -z.im
  rw [neg_mul, mul_neg]

/-- Complex frame changes on the actual open domains of the chart arrows. -/
structure OpenComplexLineFrames (C : OpenSmoothChartArrows ι A E) where
  changeFrame : A → E → ℂ
  smooth : ∀ a, ContDiffOn ℝ ∞ (changeFrame a) (C.overlap a)
  nonzero : ∀ a x, x ∈ C.overlap a → changeFrame a x ≠ 0

/-- Local connection forms with the transformation law for those frame changes. -/
structure OpenComplexLineConnection (C : OpenSmoothChartArrows ι A E)
    (L : OpenComplexLineFrames C) where
  localForm : ι → E → E [⋀^Fin 1]→L[ℝ] ℂ
  smooth : ∀ i, ContDiffOn ℝ ∞ (localForm i) (C.chart i)
  changeLocal : ∀ a x, x ∈ C.overlap a → localForm (C.source a) x =
    (localForm (C.target a) (C.arrow a x)).compContinuousLinearMap (fderiv ℝ (C.arrow a) x) +
      complexLineGaugeForm (L.changeFrame a) x

namespace OpenComplexLineConnection

variable {C : OpenSmoothChartArrows ι A E} {L : OpenComplexLineFrames C}

private theorem smooth_curvature (D : OpenComplexLineConnection C L) (i : ι) :
    ContDiffOn ℝ ∞ (realLineChernForm (D.localForm i)) (C.chart i) := by
  let T := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℝ (Fin 2) realChernCoefficient
  have hF : ContDiffOn ℝ ∞ (extDeriv (D.localForm i)) (C.chart i) :=
    (alternatizeUncurryFinCLM ℝ E ℂ).contDiff.comp_contDiffOn
      ((D.smooth i).fderiv_of_isOpen (C.chartOpen i) (by simp))
  exact T.contDiff.comp_contDiffOn hF

/-- The genuine normalized real curvature is invariant under all chart arrows. -/
def curvature (D : OpenComplexLineConnection C L) : C.forms 2 :=
  ⟨fun i => (C.chart i).indicator (realLineChernForm (D.localForm i)), by
    refine ⟨fun i => (D.smooth_curvature i).congr fun _ hx => Set.indicator_of_mem hx _, ?_, ?_⟩
    · intro i x hx
      exact Set.indicator_of_notMem hx _
    · intro a x hx
      dsimp only
      rw [Set.indicator_of_mem (C.overlapSub a hx), Set.indicator_of_mem (C.mapsTo a hx)]
      have hChart := (C.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hx)
      have hFrame := (L.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hx)
      have hTarget := (D.smooth (C.target a)).contDiffAt
        ((C.chartOpen (C.target a)).mem_nhds (C.mapsTo a hx))
      have hSource := (D.smooth (C.source a)).contDiffAt
        ((C.chartOpen (C.source a)).mem_nhds (C.overlapSub a hx))
      have hChange : D.localForm (C.source a) =ᶠ[𝓝 x] fun y =>
          (D.localForm (C.target a) (C.arrow a y)).compContinuousLinearMap
            (fderiv ℝ (C.arrow a) y) + complexLineGaugeForm (L.changeFrame a) y := by
        filter_upwards [(C.overlapOpen a).mem_nhds hx] with y hy
        exact D.changeLocal a y hy
      exact realLineChernForm_overlap (C.arrow a) (L.changeFrame a)
        (D.localForm (C.target a)) (D.localForm (C.source a))
        (hChart.of_le (by simp)) (hFrame.of_le (by simp)) (L.nonzero a x hx)
        (hTarget.differentiableAt (by simp)) (hSource.differentiableAt (by simp)) hChange⟩

theorem curvature_apply (D : OpenComplexLineConnection C L) (i : ι) {x : E}
    (hx : x ∈ C.chart i) :
    D.curvature.val i x = realLineChernForm (D.localForm i) x := Set.indicator_of_mem hx _

/-- The real curvature is closed in the actual arrow-invariant complex. -/
theorem differential_curvature (D : OpenComplexLineConnection C L) :
    C.differential 2 D.curvature = 0 := by
  apply Subtype.ext
  funext i x
  by_cases hx : x ∈ C.chart i
  · change (C.differential 2 D.curvature).val i x = 0
    rw [C.differential_apply D.curvature i hx]
    have hEq : D.curvature.val i =ᶠ[𝓝 x] realLineChernForm (D.localForm i) := by
      filter_upwards [(C.chartOpen i).mem_nhds hx] with y hy
      exact D.curvature_apply i hy
    rw [hEq.extDeriv_eq]
    exact extDeriv_realLineChernForm_eq_zero (D.localForm i)
      (((D.smooth i).contDiffAt ((C.chartOpen i).mem_nhds hx)).of_le (by simp))
  · exact (C.differential 2 D.curvature).property.2.1 i x hx

/-- The real normalized difference of two connections on the same complex line
is a genuine global one-form. The frame correction cancels on each arrow. -/
def differenceForm (D D' : OpenComplexLineConnection C L) : C.forms 1 := by
  let T := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℝ (Fin 1) realChernCoefficient
  refine ⟨fun i => (C.chart i).indicator (fun x => T (D.localForm i x - D'.localForm i x)), ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact (T.contDiff.comp_contDiffOn ((D.smooth i).sub (D'.smooth i))).congr
      fun _ hx => Set.indicator_of_mem hx _
  · intro i x hx
    exact Set.indicator_of_notMem hx _
  · intro a x hx
    dsimp only
    rw [Set.indicator_of_mem (C.overlapSub a hx), Set.indicator_of_mem (C.mapsTo a hx)]
    let P : (E [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℂ) :=
      compContinuousLinearMapCLM (fderiv ℝ (C.arrow a) x)
    have hDiff : D.localForm (C.source a) x - D'.localForm (C.source a) x =
        P (D.localForm (C.target a) (C.arrow a x) - D'.localForm (C.target a) (C.arrow a x)) := by
      rw [D.changeLocal a x hx, D'.changeLocal a x hx, add_sub_add_right_eq_sub]
      exact (_root_.map_sub P _ _).symm
    exact congrArg T hDiff

/-- Replacing the connection changes its actual curvature representative by
the exterior derivative of the globally defined difference form. -/
theorem differential_differenceForm (D D' : OpenComplexLineConnection C L) :
    C.differential 1 (D.differenceForm D') = D.curvature - D'.curvature := by
  apply Subtype.ext
  funext i x
  change (C.differential 1 (D.differenceForm D')).val i x =
    D.curvature.val i x - D'.curvature.val i x
  by_cases hx : x ∈ C.chart i
  · rw [C.differential_apply (D.differenceForm D') i hx,
      D.curvature_apply i hx, D'.curvature_apply i hx]
    have hEq : (D.differenceForm D').val i =ᶠ[𝓝 x] fun y =>
        realChernCoefficient.compContinuousAlternatingMap (D.localForm i y - D'.localForm i y) := by
      filter_upwards [(C.chartOpen i).mem_nhds hx] with y hy
      change (C.chart i).indicator (fun z => realChernCoefficient.compContinuousAlternatingMap
        (D.localForm i z - D'.localForm i z)) y = _
      exact Set.indicator_of_mem hy _
    have hD := ((D.smooth i).contDiffAt ((C.chartOpen i).mem_nhds hx)).differentiableAt (by simp)
    have hD' := ((D'.smooth i).contDiffAt ((C.chartOpen i).mem_nhds hx)).differentiableAt (by simp)
    have hFunction : (fun y => D.localForm i y - D'.localForm i y) =
        D.localForm i + (-1 : ℝ) • D'.localForm i := by
      funext y
      simp [sub_eq_add_neg]
    have hDiff : DifferentiableAt ℝ (fun y => D.localForm i y - D'.localForm i y) x := hD.sub hD'
    rw [hEq.extDeriv_eq, extDeriv_compContinuousAlternatingMap realChernCoefficient _ hDiff,
      hFunction, extDeriv_add hD (hD'.const_smul _), extDeriv_smul]
    let T := ContinuousLinearMap.compContinuousAlternatingMapCLM
      ℝ E ℂ ℝ (Fin 2) realChernCoefficient
    change T (extDeriv (D.localForm i) x + (-1 : ℝ) • extDeriv (D'.localForm i) x) =
      T (extDeriv (D.localForm i) x) - T (extDeriv (D'.localForm i) x)
    simp [sub_eq_add_neg]
  · rw [(C.differential 1 (D.differenceForm D')).property.2.1 i x hx,
      D.curvature.property.2.1 i x hx, D'.curvature.property.2.1 i x hx, sub_self]

end OpenComplexLineConnection

end WP.Geometry.Cohomology
