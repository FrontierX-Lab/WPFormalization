import Papers.WP.Proof.Geometry.ConformalMetricConstruction.OriginalChartFlowGluing
import Vendor.SmoothODE.ODE.Flow

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped ContDiff Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {A : CountableAtlas M}
  (w : AtlasWeight M A)

/-- The family is locally in the original chart and its actual position and
velocity depend smoothly on the initial-velocity parameter at the given time. -/
def OriginalPhaseSmoothAt (A : CountableAtlas M) (γ : ℂ → ℝ → M)
    (v₀ : ℂ) (i : ℕ) (t : ℝ) : Prop :=
  (∀ᶠ v in 𝓝 v₀, γ v t ∈ (A.chart i).source) ∧
    ContDiffAt ℝ ∞ (fun v => originalChartGeodesicPhase A (γ v) i t) v₀

/-- The original chart spray admits the joint smooth local flow in time and
initial chart phase, with values in the same original target. -/
theorem exists_smooth_original_chart_flow (hw : SmoothWeight M w) (i : ℕ)
    {q : ℂ × ℂ} (hq : q.1 ∈ (A.chart i).target) :
    ∃ ε > (0 : ℝ), ∃ V : Set (ℂ × ℂ), IsOpen V ∧ q ∈ V ∧
      ∃ φ : ℝ × (ℂ × ℂ) → ℂ × ℂ,
       ContDiffOn ℝ ∞ φ (Ioo (-ε) ε ×ˢ V) ∧
        ∀ x ∈ V, φ (0, x) = x ∧ ∀ t ∈ Ioo (-ε) ε,
          (φ (t, x)).1 ∈ (A.chart i).target ∧
            HasDerivAt (fun s => φ (s, x)) (chartGeodesicSpray w i (φ (t, x))) t := by
  simpa only [mem_prod, mem_univ, and_true] using
    LocallyConvex.Analysis.exists_contDiffOn_flow
      ((A.chart i).open_target.prod isOpen_univ) (n := ⊤) le_top
      (contDiffOn_chartGeodesicSpray w hw i) ⟨hq, mem_univ q.2⟩

variable [T2Space M] [IsManifold 𝓘(ℂ, ℂ) ω M]

omit [T2Space M] in
/-- Smooth dependence in a single chart transfers to any other original chart
at the same endpoint by the actual position and velocity transition. -/
theorem originalPhaseSmoothAt_chart_change {γ : ℂ → ℝ → M}
    (hγ : ∀ v, IsGeodesicCurve w (γ v)) {v₀ : ℂ} {i j : ℕ} {t : ℝ}
    (hi : OriginalPhaseSmoothAt A γ v₀ i t) (hj : γ v₀ t ∈ (A.chart j).source) :
    OriginalPhaseSmoothAt A γ v₀ j t := by
  let e := A.chart i
  let e' := A.chart j
  let T := e.symm.trans e'
  let q (v : ℂ) := originalChartGeodesicPhase A (γ v) i t
  let g (v : ℂ) := γ v t
  have hi₀ : g v₀ ∈ e.source := hi.1.self_of_nhds
  have hz : (q v₀).1 ∈ e.target := e.map_source hi₀
  have hGerm : g =ᶠ[𝓝 v₀] (e.symm ∘ fun v => (q v).1) := by
    filter_upwards [hi.1] with v hv
    exact (e.left_inv hv).symm
  have hQ : ContDiffAt ℝ ∞ q v₀ := hi.2
  have hF : ContinuousAt (fun v => (q v).1) v₀ := hQ.continuousAt.fst
  have hInv : ContinuousAt (e.symm : ℂ → M) ((q v₀).1) :=
    e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hz)
  have hComp : ContinuousAt (e.symm ∘ fun v => (q v).1) v₀ :=
    ContinuousAt.comp (f := fun v => (q v).1) hInv hF
  have hC : ContinuousAt g v₀ := hComp.congr_of_eventuallyEq hGerm
  have hNew : ∀ᶠ v in 𝓝 v₀, g v ∈ e'.source :=
    hC.preimage_mem_nhds (e'.open_source.mem_nhds hj)
  refine ⟨hNew, ?_⟩
  have hzT : (q v₀).1 ∈ T.source := by
    change (q v₀).1 ∈ e.symm.source ∩ e.symm ⁻¹' e'.source
    refine ⟨hz, ?_⟩
    change e.symm (e (g v₀)) ∈ e'.source
    rwa [e.left_inv hi₀]
  have hA : AnalyticAt ℂ T (q v₀).1 :=
    ((analytic_chart_transition (A := A) i j _ hzT).contDiffAt (T.open_source.mem_nhds hzT)).analyticAt
  have hT : ContDiffAt ℝ ∞ (T : ℂ → ℂ) (q v₀).1 := (hA.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hTd : ContDiffAt ℝ ∞ (deriv T) (q v₀).1 := (hA.deriv.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hTComp : ContDiffAt ℝ ∞ (fun v => T (q v).1) v₀ :=
    hT.comp v₀ (f := fun v => (q v).1) hQ.fst
  have hTdComp : ContDiffAt ℝ ∞ (fun v => deriv T (q v).1) v₀ :=
    hTd.comp v₀ (f := fun v => (q v).1) hQ.fst
  have hm : ContDiffAt ℝ ∞
      (fun v => (T (q v).1, deriv T (q v).1 * (q v).2)) v₀ :=
    hTComp.prodMk (hTdComp.mul hQ.snd)
  have hEq : (fun v => originalChartGeodesicPhase A (γ v) j t) =ᶠ[𝓝 v₀]
      (fun v => (T (q v).1, deriv T (q v).1 * (q v).2)) := by
    filter_upwards [hi.1, hNew] with v hv hJ
    exact originalChartGeodesicPhase_transition w (hγ v) hv hJ
  exact hm.congr_of_eventuallyEq hEq

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
/-- Each fixed time inside an original smooth chart flow inherits smooth
initial-velocity dependence from any one time slice of the true geodesics. -/
theorem originalPhaseSmoothAt_propagate (hw : SmoothWeight M w) {γ : ℂ → ℝ → M}
    (hγ : ∀ v, IsGeodesicCurve w (γ v)) {v₀ : ℂ} {i : ℕ} {s t ε : ℝ}
    (hε : 0 < ε) (V : Set (ℂ × ℂ)) (hV : IsOpen V)
    (φ : ℝ × (ℂ × ℂ) → ℂ × ℂ)
    (hφ : ContDiffOn ℝ ∞ φ (Ioo (-ε) ε ×ˢ V))
    (hODE : ∀ x ∈ V, φ (0, x) = x ∧ ∀ t ∈ Ioo (-ε) ε,
      (φ (t, x)).1 ∈ (A.chart i).target ∧
        HasDerivAt (fun τ => φ (τ, x)) (chartGeodesicSpray w i (φ (t, x))) t)
    (hStart : OriginalPhaseSmoothAt A γ v₀ i s)
    (hq₀ : originalChartGeodesicPhase A (γ v₀) i s ∈ V) (ht : t - s ∈ Ioo (-ε) ε) :
    OriginalPhaseSmoothAt A γ v₀ i t := by
  let q (v : ℂ) := originalChartGeodesicPhase A (γ v) i s
  let J : Set ℝ := Ioo (s - ε) (s + ε)
  have hJ (x : ℝ) (hx : x ∈ J) : x - s ∈ Ioo (-ε) ε := by
    change s - ε < x ∧ x < s + ε at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsJ : s ∈ J := ⟨by linarith, by linarith⟩
  have htJ : t ∈ J := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hqV : ∀ᶠ v in 𝓝 v₀, q v ∈ V := hStart.2.continuousAt.preimage_mem_nhds (hV.mem_nhds hq₀)
  have hAgreement : ∀ᶠ v in 𝓝 v₀,
      γ v t ∈ (A.chart i).source ∧ originalChartGeodesicPhase A (γ v) i t = φ (t - s, q v) := by
    filter_upwards [hStart.1, hqV] with v hv hq
    let F (x : ℝ) := φ (x - s, q v)
    have hs : q v = F s := by dsimp only [F]; rw [sub_self, (hODE _ hq).1]
    have hDest (x : ℝ) (hx : x ∈ J) : (F x).1 ∈ (A.chart i).target :=
      ((hODE _ hq).2 _ (hJ x hx)).1
    have hDeriv (x : ℝ) (hx : x ∈ J) :
        HasDerivAt F (chartGeodesicSpray w i (F x)) x := by
      have hShift : HasDerivAt (fun τ : ℝ => τ - s) 1 x := (hasDerivAt_id x).sub_const s
      simpa only [F, Function.comp_def, one_smul] using (((hODE _ hq).2 _ (hJ x hx)).2.scomp x hShift)
    exact originalChartGeodesicPhase_eq_chart_solution w hw (hγ v) i isOpen_Ioo
      (convex_Ioo _ _).isPreconnected hsJ hv hs hDest hDeriv t htJ
  have hCompose : ContDiffAt ℝ ∞ (fun v => φ (t - s, q v)) v₀ := by
    have hOpen : IsOpen (Ioo (-ε) ε ×ˢ V) := isOpen_Ioo.prod hV
    have hp : (t - s, q v₀) ∈ Ioo (-ε) ε ×ˢ V := ⟨ht, hq₀⟩
    exact ((hφ _ hp).contDiffAt (hOpen.mem_nhds hp)).comp v₀
      (f := fun v => (t - s, q v)) (contDiffAt_const.prodMk hStart.2)
  exact ⟨hAgreement.mono fun v hv => hv.1, hCompose.congr_of_eventuallyEq
    (hAgreement.mono fun v hv => hv.2)⟩

end WP.V5.Geometry.ConformalNormal.MetricConstruction
