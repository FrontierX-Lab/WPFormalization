import Papers.WP.Proof.Geometry.ConformalMetricConstruction.GeodesicUniqueness

/-! Compare smooth chart flows with the exact original complete geodesics. -/

noncomputable section
set_option autoImplicit false
open Filter Function Set
open scoped ContDiff Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {A : CountableAtlas M}

/-- Position and velocity in a literal original conformal chart. -/
def originalChartGeodesicPhase (A : CountableAtlas M) (γ : ℝ → M) (i : ℕ) (t : ℝ) :
    ℂ × ℂ :=
  ((A.chart i) (γ t), fderiv ℝ ((A.chart i) ∘ γ) t 1)

variable (w : AtlasWeight M A)

/-- An actual original geodesic supplies a smooth curve of chart phases. -/
theorem contDiffOn_originalChartGeodesicPhase {γ : ℝ → M} (hγ : IsGeodesicCurve w γ)
    (i : ℕ) :
    ContDiffOn ℝ ∞ (originalChartGeodesicPhase A γ i) (γ ⁻¹' (A.chart i).source) := by
  have hOpen := (A.chart i).open_source.preimage hγ.1
  have hZ := (hγ.2 i).1
  exact hZ.prodMk ((hZ.fderiv_of_isOpen hOpen (m := ∞) (by simp)).clm_apply contDiffOn_const)

/-- The chart-phase curve of an original geodesic solves the exact original first-order system. -/
theorem hasDerivAt_originalChartGeodesicPhase {γ : ℝ → M} (hγ : IsGeodesicCurve w γ)
    (i : ℕ) {t : ℝ} (ht : γ t ∈ (A.chart i).source) :
    HasDerivAt (originalChartGeodesicPhase A γ i)
      (chartGeodesicSpray w i (originalChartGeodesicPhase A γ i t)) t := by
  let z := (A.chart i) ∘ γ
  let v (s : ℝ) := fderiv ℝ z s 1
  have hOpen := (A.chart i).open_source.preimage hγ.1
  have hz := ((hγ.2 i).1 t ht).contDiffAt (hOpen.mem_nhds ht)
  have hv : ContDiffAt ℝ 1 v t :=
    (hz.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const
  have hzD : HasDerivAt z (v t) t := (hz.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
  have hODE : fderiv ℝ v t 1 = geodesicAcceleration w i (z t) (v t) := (hγ.2 i).2 t ht
  have hvD := (hv.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
  change HasDerivAt v (fderiv ℝ v t 1) t at hvD
  rw [hODE] at hvD
  exact hzD.prodMk hvD

variable [T2Space M]

/-- A local chart flow through an actual geodesic phase agrees throughout
its connected time domain with the original complete geodesic. -/
theorem originalChartGeodesicPhase_eq_chart_solution (hw : SmoothWeight M w)
    {γ : ℝ → M} (hγ : IsGeodesicCurve w γ) (i : ℕ)
    {J : Set ℝ} (hJ : IsOpen J) (hConn : IsPreconnected J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (hStart : γ t₀ ∈ (A.chart i).source)
    {flow : ℝ → ℂ × ℂ}
    (hStartEq : originalChartGeodesicPhase A γ i t₀ = flow t₀)
    (hTarget : ∀ t ∈ J, (flow t).1 ∈ (A.chart i).target)
    (hFlow : ∀ t ∈ J, HasDerivAt flow (chartGeodesicSpray w i (flow t)) t) :
    ∀ t ∈ J, γ t ∈ (A.chart i).source ∧ originalChartGeodesicPhase A γ i t = flow t := by
  classical
  let e := A.chart i
  let phase := originalChartGeodesicPhase A γ i
  let S : Set ℝ := {t ∈ J | γ t ∈ e.source ∧ phase t = flow t}
  have hS : IsOpen S := isOpen_iff_mem_nhds.mpr fun s hs ↦ by
    have hs' : s ∈ J ∧ γ s ∈ e.source ∧ phase s = flow s := hs
    have hj : ∀ᶠ t in 𝓝 s, t ∈ J := hJ.mem_nhds hs'.1
    have hU : ∀ᶠ t in 𝓝 s, γ t ∈ e.source :=
      (e.open_source.preimage hγ.1).mem_nhds hs'.2.1
    have hEq := chartGeodesic_germ_unique w hw i hs'.2.2 (e.map_source hs'.2.1)
      (hU.mono fun t ht ↦ hasDerivAt_originalChartGeodesicPhase w hγ i ht)
      (hj.mono hFlow)
    exact hj.and (hU.and hEq)
  have hOther : IsOpen (J \ S) := isOpen_iff_mem_nhds.mpr fun s hs ↦ by
    have hsJ : s ∈ J := hs.1
    have hj : ∀ᶠ t in 𝓝 s, t ∈ J := hJ.mem_nhds hsJ
    have hFlowCont := (hFlow s hsJ).continuousAt
    let ψ (t : ℝ) := e.symm (flow t).1
    have hFst : ContinuousAt (fun t ↦ (flow t).1) s := continuous_fst.continuousAt.comp hFlowCont
    have hΨ : ContinuousAt ψ s := by
      change ContinuousAt ((e.symm : ℂ → M) ∘ fun t ↦ (flow t).1) s
      have hInv : ContinuousAt (e.symm : ℂ → M) ((flow s).1) :=
        e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (hTarget s hsJ))
      exact Filter.Tendsto.comp (f := fun t : ℝ ↦ (flow t).1) (g := (e.symm : ℂ → M)) hInv hFst
    by_cases hPos : γ s = ψ s
    · have hsChart : γ s ∈ e.source := hPos ▸ e.map_target (hTarget s hsJ)
      have hNot : phase s ≠ flow s := fun hEq ↦ hs.2 ⟨hsJ, hsChart, hEq⟩
      have hPhaseCont := (contDiffOn_originalChartGeodesicPhase w hγ i).continuousOn.continuousAt
        ((e.open_source.preimage hγ.1).mem_nhds hsChart)
      have hNear : ∀ᶠ t in 𝓝 s, phase t ≠ flow t :=
        (hPhaseCont.prodMk hFlowCont).eventually_mem
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
            (show (phase s, flow s) ∈ {q : (ℂ × ℂ) × (ℂ × ℂ) | q.1 ≠ q.2} from hNot))
      exact hj.and (hNear.mono fun t ht hs' ↦ ht hs'.2.2)
    · have hNear : ∀ᶠ t in 𝓝 s, γ t ≠ ψ t :=
        (hγ.1.continuousAt.prodMk hΨ).eventually_mem
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
            (show (γ s, ψ s) ∈ {q : M × M | q.1 ≠ q.2} from hPos))
      filter_upwards [hj, hNear] with t ht hNe
      refine ⟨ht, fun ht' ↦ hNe ?_⟩
      have hEq : (phase t).1 = (flow t).1 := congrArg Prod.fst ht'.2.2
      change e (γ t) = (flow t).1 at hEq
      exact (e.left_inv ht'.2.1).symm.trans (congrArg e.symm hEq)
  have hSub : J ⊆ S := hConn.subset_left_of_subset_union hS hOther
    disjoint_sdiff_right (fun t ht ↦ if h : t ∈ S then Or.inl h else Or.inr ⟨ht, h⟩)
    ⟨t₀, ht₀, ⟨ht₀, hStart, hStartEq⟩⟩
  exact fun t ht ↦ (hSub ht).2

variable [IsManifold 𝓘(ℂ, ℂ) ω M]

omit [T2Space M] in
/-- The two phases of one original geodesic are linked by the exact smooth
change of tangent coordinates. -/
theorem originalChartGeodesicPhase_transition {γ : ℝ → M} (hγ : IsGeodesicCurve w γ)
    {i j : ℕ} {t : ℝ} (hi : γ t ∈ (A.chart i).source) (hj : γ t ∈ (A.chart j).source) :
    let T := (A.chart i).symm.trans (A.chart j)
    let z := originalChartGeodesicPhase A γ i t
    originalChartGeodesicPhase A γ j t = (T z.1, deriv T z.1 * z.2) := by
  intro T z
  have hC : IsC1Curve A γ := ⟨hγ.1, fun i ↦ (hγ.2 i).1.of_le (by simp)⟩
  refine Prod.ext ?_ (chart_velocity_transition hC hi hj)
  change (A.chart j) (γ t) = (A.chart j) ((A.chart i).symm ((A.chart i) (γ t)))
  rw [(A.chart i).left_inv hi]

end WP.V5.Geometry.ConformalNormal.MetricConstruction
