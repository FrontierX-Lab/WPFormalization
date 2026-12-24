import Papers.WP.Proof.Geometry.ConformalMetricConstruction.SmoothOriginalChartPhase
import Mathlib.Topology.Connected.Clopen

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped ContDiff Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

/-- Smooth initial-velocity dependence along a complete original family
propagates to all time slices and through every chart at the endpoint. -/
theorem originalPhaseSmoothAt_all_times (hw : SmoothWeight M w)
    {γ : ℂ → ℝ → M} (hγ : ∀ v, IsGeodesicCurve w (γ v)) {v₀ : ℂ}
    {i₀ : ℕ} {t₀ : ℝ} (hInitial : OriginalPhaseSmoothAt A γ v₀ i₀ t₀)
    (t : ℝ) (i : ℕ) (hi : γ v₀ t ∈ (A.chart i).source) :
    OriginalPhaseSmoothAt A γ v₀ i t := by
  let S : Set ℝ := {s | ∃ j, OriginalPhaseSmoothAt A γ v₀ j s}
  have hOpen : IsOpen S := isOpen_iff_mem_nhds.mpr fun s hs => by
    obtain ⟨j, hj⟩ := hs
    let e := A.chart j
    let q := originalChartGeodesicPhase A (γ v₀) j s
    have hq : q.1 ∈ e.target := e.map_source (hj.1.self_of_nhds)
    obtain ⟨ε, hε, V, hV, hqV, φ, hφ, hODE⟩ := exists_smooth_original_chart_flow w hw j hq
    have hMem : s - s ∈ Ioo (-ε) ε := by rw [sub_self]; exact ⟨neg_lt_zero.mpr hε, hε⟩
    have hN : ∀ᶠ t in 𝓝 s, t - s ∈ Ioo (-ε) ε :=
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hMem)
    exact hN.mono fun t ht => ⟨j, originalPhaseSmoothAt_propagate w hw hγ hε V hV φ hφ hODE hj hqV ht⟩
  have hClosed : IsClosed S := isClosed_of_closure_subset fun t ht => by
    let j := chartIndex A (γ v₀ t)
    let e := A.chart j
    let q (s : ℝ) := originalChartGeodesicPhase A (γ v₀) j s
    have hΓ : IsGeodesicCurve w (γ v₀) := hγ v₀
    have hChart : γ v₀ t ∈ e.source := chartIndex_mem A (γ v₀ t)
    have hq : (q t).1 ∈ e.target := e.map_source hChart
    obtain ⟨ε, hε, V, hV, hqt, φ, hφ, hODE⟩ := exists_smooth_original_chart_flow w hw j hq
    have hNearΓ : ∀ᶠ s in 𝓝 t, γ v₀ s ∈ e.source :=
      (hΓ.1.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hChart))
    have hOpenChart := e.open_source.preimage hΓ.1
    have hQCont : ContinuousAt q t :=
      ((contDiffOn_originalChartGeodesicPhase w hΓ j).continuousOn).continuousAt (hOpenChart.mem_nhds hChart)
    have hNearQ : ∀ᶠ s in 𝓝 t, q s ∈ V := hQCont.preimage_mem_nhds (hV.mem_nhds hqt)
    have hMem : t - t ∈ Ioo (-ε) ε := by rw [sub_self]; exact ⟨neg_lt_zero.mpr hε, hε⟩
    have hNearT : ∀ᶠ s in 𝓝 t, t - s ∈ Ioo (-ε) ε :=
      (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hMem)
    let _ : NeBot (𝓝[S] t) := mem_closure_iff_nhdsWithin_neBot.mp ht
    have hNearS : ∀ᶠ s in 𝓝[S] t, s ∈ S := self_mem_nhdsWithin
    have hNear : ∀ᶠ s in 𝓝[S] t, s ∈ S ∧ γ v₀ s ∈ e.source ∧ q s ∈ V ∧
        t - s ∈ Ioo (-ε) ε :=
      hNearS.and ((hNearΓ.and (hNearQ.and hNearT)).filter_mono nhdsWithin_le_nhds)
    obtain ⟨s, ⟨k, hk⟩, hsChart, hsq, hst⟩ := hNear.exists
    have hStart : OriginalPhaseSmoothAt A γ v₀ j s := originalPhaseSmoothAt_chart_change w hγ hk hsChart
    exact ⟨j, originalPhaseSmoothAt_propagate w hw hγ hε V hV φ hφ hODE hStart hsq hst⟩
  have hAll : S = univ := (show IsClopen S from ⟨hClosed, hOpen⟩).eq_univ ⟨t₀, i₀, hInitial⟩
  obtain ⟨j, hj⟩ : t ∈ S := hAll.symm ▸ mem_univ t
  exact originalPhaseSmoothAt_chart_change w hγ hj hi

variable [CompactSpace M]

/-- The actual exponential has smooth coordinate representatives at every
initial velocity, without assuming that the exponential is invertible. -/
theorem original_exponential_smooth_in_chart (hw : SmoothWeight M w)
    (p : M) (v₀ : ℂ) (i : ℕ) (hi : exponential w p v₀ ∈ (A.chart i).source) :
    (∀ᶠ v in 𝓝 v₀, exponential w p v ∈ (A.chart i).source) ∧
      ContDiffAt ℝ ∞ (fun v => (A.chart i) (exponential w p v)) v₀ := by
  classical
  choose γ hγ hUnique using original_geodesicallyComplete w hw p
  have hExp (v : ℂ) : exponential w p v = γ v 1 := by
    let hex : ∃ c, InitialGeodesic w p v c := ⟨γ v, hγ v⟩
    rw [exponential, dite_eq_left hex]
    exact congrArg (fun c : ℝ → M => c 1) (hUnique v _ (Classical.choose_spec hex))
  let i₀ := chartIndex A p
  have hInitial : OriginalPhaseSmoothAt A γ v₀ i₀ 0 := by
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · rw [(hγ v).2.1]
      exact chartIndex_mem A p
    have hPhase : (fun v => originalChartGeodesicPhase A (γ v) i₀ 0) =
        fun v => ((A.chart i₀) p, v) := by
      funext v
      exact Prod.ext (congrArg (A.chart i₀) (hγ v).2.1) (hγ v).2.2
    rw [hPhase]
    exact contDiffAt_const.prodMk contDiffAt_id
  have hFin : OriginalPhaseSmoothAt A γ v₀ i 1 :=
    originalPhaseSmoothAt_all_times w hw (fun v => (hγ v).1) hInitial 1 i (hExp v₀ ▸ hi)
  refine ⟨hFin.1.mono fun v hv => hExp v ▸ hv, ?_⟩
  have hS := hFin.2.fst
  have he : (fun v => (A.chart i) (exponential w p v)) =
      (fun v => (originalChartGeodesicPhase A (γ v) i 1).1) := by
    funext v
    exact congrArg (A.chart i) (hExp v)
  rwa [he]

/-- For a fixed basepoint the genuine exponential is continuous on the whole
velocity space. -/
theorem continuous_original_exponential (hw : SmoothWeight M w) (p : M) :
    Continuous (exponential w p) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  let i := chartIndex A (exponential w p v)
  let e := A.chart i
  let F : ℂ → ℂ := e ∘ exponential w p
  have hv : exponential w p v ∈ e.source := chartIndex_mem A (exponential w p v)
  obtain ⟨hNear, hF⟩ := original_exponential_smooth_in_chart w hw p v i hv
  have hInv : ContinuousAt (e.symm : ℂ → M) (F v) :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source hv))
  apply (hInv.comp hF.continuousAt).congr_of_eventuallyEq
  filter_upwards [hNear] with u hu
  exact (e.left_inv hu).symm

end WP.V5.Geometry.ConformalNormal.MetricConstruction
