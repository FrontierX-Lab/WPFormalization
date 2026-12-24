import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalMetricBall

/-! Change of variables and two-sided comparison of the original area in
its actual normal exponential coordinates. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

/-- Change of variables for an injective measurable part of the original
exponential lying in one original chart. -/
theorem original_setLIntegral_exp_in_one_chart
    {p : M} (i : ℕ) {S : Set ℂ} (hS : MeasurableSet S)
    (hV : MeasurableSet (exponential w p '' S))
    (hVc : exponential w p '' S ⊆ (A.chart i).source)
    (hE : InjOn (exponential w p) S)
    (hD : ∀ x ∈ S, DifferentiableAt ℝ ((A.chart i) ∘ exponential w p) x)
    (P : M → ℝ≥0∞) :
    let F := (A.chart i) ∘ exponential w p
    (∫⁻ q in exponential w p '' S, P q ∂areaMeasure w) =
    ∫⁻ x in S, ENNReal.ofReal (w.weight i (F x) * |(fderiv ℝ F x).det|) *
      P (exponential w p x) := by
  intro F
  let E := exponential w p
  let e := A.chart i
  let V := E '' S
  let T := F '' S
  have hEnd (x : ℂ) (hx : x ∈ S) : E x ∈ e.source := hVc ⟨x, hx, rfl⟩
  have hDF (x : ℂ) (hx : x ∈ S) : HasFDerivWithinAt F (fderiv ℝ F x) S x :=
    (hD x hx).hasFDerivAt.hasFDerivWithinAt
  have hFi : InjOn F S := (e.injOn.comp hE) hEnd
  have hTm : MeasurableSet T := measurable_image_of_fderivWithin hS hDF hFi
  have hT : T ⊆ e.target := by
    rintro z ⟨x, hx, rfl⟩
    exact e.map_source (hEnd x hx)
  have hTiff (z : ℂ) (hz : z ∈ e.target) : z ∈ T ↔ e.symm z ∈ V := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (e.left_inv (hEnd x hx)).symm⟩
    · rintro ⟨x, hx, hEq⟩
      exact ⟨x, hx, show e (E x) = z from hEq ▸ e.right_inv hz⟩
  have hChart : (∫⁻ q in V, P q ∂areaMeasure w) =
      ∫⁻ z in T, P (e.symm z) ∂coordinateArea w i := by
    calc
      _ = ∫⁻ q in e.source, V.indicator P q ∂areaMeasure w := by
        rw [lintegral_indicator hV, Measure.restrict_restrict hV, inter_eq_left.mpr hVc]
      _ = ∫⁻ z in e.target, V.indicator P (e.symm z) ∂coordinateArea w i :=
        WP.V5.Spectral.NormalWeakH1.normal_area_chart_lintegral A w i (V.indicator P)
      _ = ∫⁻ z in e.target, T.indicator (fun z ↦ P (e.symm z)) z ∂coordinateArea w i := by
        apply setLIntegral_congr_fun e.open_target.measurableSet
        intro z hz
        change V.indicator P (e.symm z) = T.indicator (fun y ↦ P (e.symm y)) z
        by_cases hzT : z ∈ T
        · rw [indicator_of_mem ((hTiff z hz).mp hzT), indicator_of_mem hzT]
        · rw [indicator_of_notMem (fun h ↦ hzT ((hTiff z hz).mpr h)), indicator_of_notMem hzT]
      _ = _ := by
        rw [lintegral_indicator hTm, Measure.restrict_restrict hTm, inter_eq_left.mpr hT]
  have hWeight : AEMeasurable (fun z ↦ ENNReal.ofReal (w.weight i z)) (volume.restrict T) :=
    (((w.continuous i).mono hT).aemeasurable hTm).ennreal_ofReal
  rw [hChart, coordinateArea, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ volume
    hWeight _ hTm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hJac := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hDF hFi
    (fun z ↦ ENNReal.ofReal (w.weight i z) * P (e.symm z))
  change (∫⁻ z in F '' S, ENNReal.ofReal (w.weight i z) * P (e.symm z)) = _
  rw [hJac]
  apply setLIntegral_congr_fun hS
  intro x hx
  change ENNReal.ofReal |(fderiv ℝ F x).det| *
    (ENNReal.ofReal (w.weight i (F x)) * P (e.symm (F x))) =
      ENNReal.ofReal (w.weight i (F x) * |(fderiv ℝ F x).det|) * P (E x)
  have hInv : e.symm (F x) = E x := e.left_inv (hEnd x hx)
  rw [hInv, ← mul_assoc, mul_comm (ENNReal.ofReal |(fderiv ℝ F x).det|),
    ← ENNReal.ofReal_mul (w.positive i (F x) (e.map_source (hEnd x hx))).le]

set_option maxHeartbeats 900000 in
-- The integrals use both the original countable partition and its pullback.
/-- Comparability of the original area with Euclidean area in the genuine
original normal chart. The integral may use any nonnegative representative. -/
theorem original_normal_lintegral_comparison
    (hComplete : GeodesicallyComplete w) (hw : SmoothWeight M w)
    {p : M} {r R K : ℝ} (h : IsNormalRadius w p r)
    (hR : 0 ≤ R) (hRr : R < r) (hK : 0 ≤ K) (hSmall : K * R ^ 2 ≤ 1 / 4)
    (hCurvature : ∀ i z, z ∈ (A.chart i).target → |localCurvature w i z| ≤ K)
    {S : Set ℂ} (hS : MeasurableSet S)
    (hSR : ∀ x ∈ S, Real.sqrt (pointWeight w p) * ‖x‖ ≤ R)
    (P : M → ℝ≥0∞) :
    ENNReal.ofReal (pointWeight w p / 2) * (∫⁻ x in S, P (exponential w p x)) ≤
        (∫⁻ q in exponential w p '' S, P q ∂areaMeasure w) ∧
    (∫⁻ q in exponential w p '' S, P q ∂areaMeasure w) ≤
        ENNReal.ofReal (3 / 2 * pointWeight w p) * (∫⁻ x in S, P (exponential w p x)) := by
  classical
  let E := exponential w p
  let V := E '' S
  let U := tangentBall w p r
  have hSU : S ⊆ U := fun x hx ↦
    (mem_tangentBall_iff_physical_norm w p r x).mpr ((hSR x hx).trans_lt hRr)
  obtain ⟨W, B, hB, hEW, _, hL, hR'⟩ := exists_original_normal_inverse w h
  let E' := (U : Set ℂ).piecewise E (fun _ ↦ p)
  let B' := (W : Set M).piecewise B (fun _ ↦ 0)
  have hEm : Measurable E' :=
    (contMDiffOn_original_exponential w h).continuousOn.measurable_piecewise
      continuousOn_const U.isOpen.measurableSet
  have hBm : Measurable B' := hB.continuousOn.measurable_piecewise
    continuousOn_const W.isOpen.measurableSet
  have hVm : MeasurableSet V := by
    have hVeq : V = (W : Set M) ∩ B' ⁻¹' S := by
      rw [show V = _ from original_exponential_image_eq_normal_inverse_preimage w hEW hL hR' hSU]
      ext q
      by_cases hq : q ∈ W <;> simp [B', hq]
    rw [hVeq]
    exact W.isOpen.measurableSet.inter (hS.preimage hBm)
  let V₁ (i : ℕ) := V ∩ chartCell A i
  let S₁ (i : ℕ) := S ∩ E ⁻¹' chartCell A i
  have hSi (i : ℕ) : MeasurableSet (S₁ i) := by
    have hEq : S₁ i = S ∩ E' ⁻¹' chartCell A i := by
      ext x
      by_cases hx : x ∈ S
      · simp [S₁, E', U, hx, hSU hx]
      · simp [S₁, hx]
    rw [hEq]
    exact hS.inter ((chartCell_measurable A i).preimage hEm)
  have hVi (i : ℕ) : MeasurableSet (V₁ i) := hVm.inter (chartCell_measurable A i)
  have hSdec : (⋃ i, S₁ i) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hi.1
    · intro hx
      exact mem_iUnion.mpr ⟨chartIndex A (E x), hx, point_mem_first_cell A (E x)⟩
  have hVdec : (⋃ i, V₁ i) = V := by
    ext q
    constructor
    · intro hq
      obtain ⟨i, hi⟩ := mem_iUnion.mp hq
      exact hi.1
    · intro hq
      exact mem_iUnion.mpr ⟨chartIndex A q, hq, point_mem_first_cell A q⟩
  have hSd : Pairwise (Disjoint on S₁) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    exact (disjoint_left.mp (chartCell_pairwiseDisjoint A hij)) hi.2 hj.2
  have hVd : Pairwise (Disjoint on V₁) := by
    intro i j hij
    apply disjoint_left.mpr
    intro q hi hj
    exact (disjoint_left.mp (chartCell_pairwiseDisjoint A hij)) hi.2 hj.2
  have hImage (i : ℕ) : E '' (S₁ i) = V₁ i := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
    · rintro ⟨⟨x, hx, rfl⟩, hq⟩
      exact ⟨x, ⟨hx, hq⟩, rfl⟩
  have hNZ : ∀ᵐ x : ℂ ∂volume, x ≠ 0 := by simp [ae_iff]
  let lo := ENNReal.ofReal (pointWeight w p / 2)
  let hi := ENNReal.ofReal (3 / 2 * pointWeight w p)
  have hCmp (i : ℕ) :
      (∫⁻ x in S₁ i, lo * P (E x)) ≤ (∫⁻ q in V₁ i, P q ∂areaMeasure w) ∧
      (∫⁻ q in V₁ i, P q ∂areaMeasure w) ≤ (∫⁻ x in S₁ i, hi * P (E x)) := by
    have hImg : MeasurableSet (E '' S₁ i) := hImage i ▸ hVi i
    have hSub : E '' S₁ i ⊆ (A.chart i).source := by rw [hImage]; exact fun q hq ↦ hq.2.1
    have hd := original_setLIntegral_exp_in_one_chart w i (hSi i)
      hImg hSub (hL.injOn.mono fun x hx ↦ hSU hx.1)
      (fun x hx ↦ (contDiffAt_original_exponential_chart w h i (hSU hx.1) hx.2.1).differentiableAt
        (by simp)) P
    change (∫⁻ q in E '' S₁ i, P q ∂areaMeasure w) =
      (∫⁻ x in S₁ i, ENNReal.ofReal (w.weight i ((A.chart i) (E x)) *
        |(fderiv ℝ ((A.chart i) ∘ E) x).det|) * P (E x)) at hd
    rw [hImage] at hd
    rw [hd]
    constructor <;> apply setLIntegral_mono_ae' (hSi i) <;>
      filter_upwards [hNZ] with x hx0 hx
    · have hD := original_exponential_area_and_energy_comparison w hComplete hw h hR hRr hK hSmall
        hCurvature i hx0 (hSR x hx.1) hx.2.1
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hD.1.1) le_rfl
    · have hD := original_exponential_area_and_energy_comparison w hComplete hw h hR hRr hK hSmall
        hCurvature i hx0 (hSR x hx.1) hx.2.1
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hD.1.2) le_rfl
  change lo * (∫⁻ x in S, P (E x)) ≤ (∫⁻ q in V, P q ∂areaMeasure w) ∧
    (∫⁻ q in V, P q ∂areaMeasure w) ≤ hi * (∫⁻ x in S, P (E x))
  rw [← lintegral_const_mul' lo _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' hi _ ENNReal.ofReal_ne_top, ← hSdec, ← hVdec]
  simp only [lintegral_iUnion hSi hSd, lintegral_iUnion hVi hVd]
  exact ⟨ENNReal.tsum_le_tsum fun i ↦ (hCmp i).1, ENNReal.tsum_le_tsum fun i ↦ (hCmp i).2⟩

end WP.V5.Geometry.ConformalNormal.MetricConstruction
