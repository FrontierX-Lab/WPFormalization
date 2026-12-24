import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalAreaComparison

/-! The actual original metric ball transported by the actual normal inverse. -/

noncomputable section
set_option autoImplicit false
open Function MeasureTheory Metric Set
open scoped ENNReal Manifold

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

open WP.V5.MeasuredGeometry

/-- Push the actual physical ball to the actual normal disk. Its pushforward
measure lies between the two constant multiples of ordinary Lebesgue area. -/
theorem exists_original_normal_measure_pushforward
    (X : ProperPointedMeasured) (G : SmoothRealization X) (p : X)
    {r a K : ℝ} (h : letI := G.charts; IsNormalRadius G.weight p r)
    (ha : 0 < a) (har : a < r) (hK : 0 ≤ K) (hSmall : K * a ^ 2 ≤ 1 / 4)
    (hCurvature : ∀ i z, letI := G.charts
      z ∈ (G.atlas.chart i).target → |localCurvature G.weight i z| ≤ K) :
    letI := G.charts
    let w := G.weight
    let S := (tangentBall w p a : Set ℂ)
    let V := ball p a
    ∃ B : X → ℂ, Measurable B ∧ MapsTo B V S ∧
      LeftInvOn B (exponential w p) S ∧ RightInvOn B (exponential w p) V ∧
      let ν := Measure.map B (X.measure.restrict V)
      ENNReal.ofReal (pointWeight w p / 2) • volume.restrict S ≤ ν ∧
      ν ≤ ENNReal.ofReal (3 / 2 * pointWeight w p) • volume.restrict S := by
  classical
  let _ := G.charts
  let _ := G.analytic
  intro w S V
  let E := exponential w p
  have hImg : E '' S = V := original_exponential_image_eq_metric_ball X G p h ha har
  have hS : MeasurableSet S := (tangentBall w p a).isOpen.measurableSet
  have hSR (x : ℂ) (hx : x ∈ S) : Real.sqrt (pointWeight w p) * ‖x‖ ≤ a :=
    ((mem_tangentBall_iff_physical_norm w p a x).mp hx).le
  have hSU : S ⊆ tangentBall w p r := fun x hx ↦
    (mem_tangentBall_iff_physical_norm w p r x).mpr ((hSR x hx).trans_lt har)
  obtain ⟨W, B, hB, hEW, _, hL, hR⟩ := exists_original_normal_inverse w h
  let B' := (W : Set X).piecewise B (fun _ ↦ 0)
  have hBm : Measurable B' := hB.continuousOn.measurable_piecewise
    continuousOn_const W.isOpen.measurableSet
  have hVeq : V = (W : Set X) ∩ B ⁻¹' S :=
    hImg.symm.trans (original_exponential_image_eq_normal_inverse_preimage w hEW hL hR hSU)
  have hB' (q : X) (hq : q ∈ V) : B' q = B q := by
    have hq' := hq
    rw [hVeq] at hq'
    exact piecewise_eq_of_mem _ _ _ hq'.1
  have hL' : LeftInvOn B' E S := by
    intro x hx
    have hx' : E x ∈ V := hImg ▸ mem_image_of_mem E hx
    exact (hB' _ hx').trans (hL (hSU hx))
  have hMaps : MapsTo B' V S := by
    intro q hq
    rw [hB' q hq]
    exact (show q ∈ (W : Set X) ∩ B ⁻¹' S from hVeq ▸ hq).2
  have hR' : RightInvOn B' E V := by
    intro q hq
    rw [hB' q hq]
    exact hR (show q ∈ (W : Set X) ∩ B ⁻¹' S from hVeq ▸ hq).1
  refine ⟨B', hBm, hMaps, hL', hR', ?_⟩
  let ν := Measure.map B' (X.measure.restrict V)
  have hC (T : Set ℂ) (hT : MeasurableSet T) :
      ENNReal.ofReal (pointWeight w p / 2) * (volume.restrict S) T ≤ ν T ∧
      ν T ≤ ENNReal.ofReal (3 / 2 * pointWeight w p) * (volume.restrict S) T := by
    let P (q : X) := T.indicator (fun _ ↦ (1 : ℝ≥0∞)) (B' q)
    have hComp := original_normal_lintegral_comparison w G.complete_geodesics G.smooth h
      ha.le har hK hSmall hCurvature hS hSR P
    have hPL : (∫⁻ x in S, P (E x)) = (volume.restrict S) T := by
      rw [← lintegral_indicator_one hT]
      apply setLIntegral_congr_fun hS
      intro x hx
      change T.indicator (fun _ ↦ (1 : ℝ≥0∞)) (B' (E x)) = T.indicator 1 x
      rw [hL' hx]
      rfl
    have hPR : (∫⁻ q in E '' S, P q ∂areaMeasure w) = ν T := by
      rw [hImg, ← G.area_eq, ← lintegral_indicator_one hT]
      exact (lintegral_map (measurable_const.indicator hT) hBm).symm
    rwa [hPL, hPR] at hComp
  exact ⟨Measure.le_iff.mpr fun T hT ↦ (hC T hT).1,
    Measure.le_iff.mpr fun T hT ↦ (hC T hT).2⟩

end WP.V5.Geometry.ConformalNormal.MetricConstruction
