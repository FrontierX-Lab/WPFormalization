import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPClosedDevelopingChartAreaFormula
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The genuine real developing coordinates have the correct integrated
hyperbolic density on every fixed compact exterior or collar chart piece. -/

noncomputable section

namespace WP.V5.GenuineChildCut

open Set Filter MeasureTheory
open scoped Topology

local notation "E₂" => ℝ × ℝ

/-- Original compact chart pieces have the true hyperbolic area limit
when the deformed real chart and its first derivative approach the same
original zero-defect chart. -/
theorem actualWPClosedDevelopingAreaDensity_tendsto_integral_of_subset
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : H × E₂ → E₂) {O : Set H} {S K : Set E₂}
    (hO : IsOpen O) (hO₀ : 0 ∈ O) (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hF : ContDiffOn ℝ 1 F (O ×ˢ S)) (hHeight : ∀ q ∈ O ×ˢ S, 0 < (F q).2)
    (hBase : ∀ x ∈ S, F (0, x) = x) {B : Set E₂}
    (hB : MeasurableSet B) (hBK : B ⊆ K) :
    Tendsto (fun θ => ∫ x in B, actualWPClosedDevelopingAreaDensity F (θ, x)) (𝓝 (0 : H))
      (𝓝 (∫ x in B, (x.2 ^ 2)⁻¹)) := by
  let U := O ×ˢ S
  let L := actualWPClosedExteriorChartDerivative F
  let J := actualWPClosedDevelopingAreaDensity F
  have hU : IsOpen U := hO.prod hS
  have hL : ContinuousOn L U :=
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_comp continuousOn_const
  have hJ : ContinuousOn J U :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn hL).abs.div
      (hF.continuousOn.snd.pow 2) (fun q hq => pow_ne_zero _ (hHeight q hq).ne')
  have hJ₀ (x : E₂) (hx : x ∈ K) : J (0, x) = (x.2 ^ 2)⁻¹ := by
    have hX : ((0 : H), x) ∈ U := ⟨hO₀, hKS hx⟩
    have hDiff := ((hF.contDiffAt (hU.mem_nhds hX)).differentiableAt_one.hasFDerivAt).comp x
      (hasFDerivAt_prodMk_right (0 : H) x)
    have hEq : (fun y : E₂ => F (0, y)) =ᶠ[𝓝 x] id :=
      mem_of_superset (hS.mem_nhds (hKS hx)) fun y hy => hBase y hy
    have hId := (hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq hEq
    have hL₀ : L (0, x) = ContinuousLinearMap.id ℝ E₂ := hDiff.fderiv.symm.trans hId.fderiv
    have hDet : (L (0, x)).det = 1 := by
      rw [hL₀]
      exact LinearMap.det_id
    change |(L (0, x)).det| / (F (0, x)).2 ^ 2 = _
    rw [hDet, abs_one, hBase x (hKS hx), one_div]
  have hStart : ({0} : Set H) ×ˢ K ⊆ U := by
    rintro ⟨θ, x⟩ ⟨hθ, hx⟩
    exact ⟨(mem_singleton_iff.mp hθ).symm ▸ hO₀, hKS hx⟩
  have hBounded : BddAbove ((fun q => |J q|) '' (({0} : Set H) ×ˢ K)) :=
    ((isCompact_singleton.prod hK).image_of_continuousOn (hJ.abs.mono hStart)).bddAbove
  obtain ⟨b, hb⟩ := hBounded
  let V := U ∩ (fun q => |J q|) ⁻¹' Iio (b + 1)
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    have hn := hU.mem_nhds hq.1
    exact inter_mem hn ((hJ.abs.continuousAt hn) (isOpen_Iio.mem_nhds hq.2))
  have hStartV : ({0} : Set H) ×ˢ K ⊆ V := by
    intro q hq
    exact ⟨hStart hq, (hb ⟨q, hq, rfl⟩).trans_lt (lt_add_one _)⟩
  obtain ⟨P, W, hP, _, hP₀, hKW, hPW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hV hStartV
  let μ := (volume : Measure E₂).restrict B
  let : IsFiniteMeasure μ := ⟨by
    change ((volume : Measure E₂).restrict B) univ < ⊤
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono hBK).trans_lt hK.measure_lt_top⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => b + 1)
  · filter_upwards [hO.mem_nhds hO₀] with θ hθ
    have hC : Continuous (fun x : B => J (θ, x.val)) :=
      hJ.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        (fun x => ⟨hθ, hKS (hBK x.property)⟩)
    exact (aemeasurable_restrict_of_measurable_subtype hB
      hC.measurable).aestronglyMeasurable
  · filter_upwards [hP.mem_nhds (hP₀ rfl)] with θ hθ
    filter_upwards [ae_restrict_mem hB] with x hx
    simpa only [Real.norm_eq_abs] using (show |J (θ, x)| < b + 1 from (hPW ⟨hθ, hKW (hBK hx)⟩).2).le
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem hB] with x hx
    have hCont : ContinuousAt (fun θ : H => J (θ, x)) 0 :=
      (hJ.continuousAt (hU.mem_nhds ⟨hO₀, hKS (hBK hx)⟩)).comp'
        (continuous_id.prodMk continuous_const).continuousAt
    rw [← hJ₀ x (hBK hx)]
    exact hCont.tendsto

/-- The same limit holds on the entire original compact piece. -/
theorem actualWPClosedDevelopingAreaDensity_tendsto_integral
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (F : H × E₂ → E₂) {O : Set H} {S K : Set E₂}
    (hO : IsOpen O) (hO₀ : 0 ∈ O) (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hF : ContDiffOn ℝ 1 F (O ×ˢ S)) (hHeight : ∀ q ∈ O ×ˢ S, 0 < (F q).2)
    (hBase : ∀ x ∈ S, F (0, x) = x) :
    Tendsto (fun θ => ∫ x in K, actualWPClosedDevelopingAreaDensity F (θ, x)) (𝓝 (0 : H))
      (𝓝 (∫ x in K, (x.2 ^ 2)⁻¹)) :=
  actualWPClosedDevelopingAreaDensity_tendsto_integral_of_subset F hO hO₀ hS hK hKS hF
    hHeight hBase hK.isClosed.measurableSet subset_rfl

end WP.V5.GenuineChildCut
