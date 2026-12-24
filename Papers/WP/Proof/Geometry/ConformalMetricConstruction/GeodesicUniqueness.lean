import Papers.WP.Proof.Geometry.ConformalMetricConstruction.GlobalGeodesic
import Mathlib.Topology.Connected.Clopen

noncomputable section
set_option autoImplicit false
open Filter Function Set
open scoped ContDiff Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

private theorem chart_phase_hasDerivAt {γ : ℝ → M} (hγ : IsGeodesicCurve w γ)
    (i : ℕ) {t : ℝ} (ht : γ t ∈ (A.chart i).source) :
    let z := (A.chart i) ∘ γ
    let v (s : ℝ) := fderiv ℝ z s 1
    let α (s : ℝ) := (z s, v s)
    HasDerivAt α (chartGeodesicSpray w i (α t)) t := by
  intro z v α
  have hOpen := (A.chart i).open_source.preimage hγ.1
  have hz := ((hγ.2 i).1 t ht).contDiffAt (hOpen.mem_nhds ht)
  have hv : ContDiffAt ℝ 1 v t := (hz.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const
  have hzD : HasDerivAt z (v t) t := (hz.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
  have hvD := (hv.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
  change HasDerivAt v (fderiv ℝ v t 1) t at hvD
  rw [(hγ.2 i).2 t ht] at hvD
  exact hzD.prodMk hvD

variable [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M]

/-- Initial position and velocity determine a global solution of the original
equation. Agreement of the two actual phases is open by chart ODE uniqueness
and closed by local continuity of the same coordinate velocities. -/
theorem original_initial_geodesic_unique (hw : SmoothWeight M w) {p : M} {v : ℂ} {γ η : ℝ → M}
    (hγ : InitialGeodesic w p v γ) (hη : InitialGeodesic w p v η) : γ = η := by
  obtain ⟨hΓ, hΓ0, hΓv⟩ := hγ
  obtain ⟨hΗ, hΗ0, hΗv⟩ := hη
  let vel (f : ℝ → M) (i : ℕ) (t : ℝ) := fderiv ℝ ((A.chart i) ∘ f) t 1
  let S : Set ℝ := {t | γ t = η t ∧ ∀ i, γ t ∈ (A.chart i).source → vel γ i t = vel η i t}
  have hOpen : IsOpen S := isOpen_iff_mem_nhds.mpr fun t ht => by
    let i := chartIndex A (γ t)
    let e := A.chart i
    have hΓi : γ t ∈ e.source := chartIndex_mem A (γ t)
    have hΗi : η t ∈ e.source := ht.1 ▸ hΓi
    let α (s : ℝ) := (e (γ s), vel γ i s)
    let β (s : ℝ) := (e (η s), vel η i s)
    have hΓnear : ∀ᶠ s in 𝓝 t, γ s ∈ e.source := (e.open_source.preimage hΓ.1).mem_nhds hΓi
    have hΗnear : ∀ᶠ s in 𝓝 t, η s ∈ e.source := (e.open_source.preimage hΗ.1).mem_nhds hΗi
    have hPhase : α t = β t := Prod.ext (congrArg e ht.1) (ht.2 i hΓi)
    have hPair := chartGeodesic_germ_unique w hw i hPhase (e.map_source hΓi)
      (hΓnear.mono fun _ hs => chart_phase_hasDerivAt w hΓ i hs)
      (hΗnear.mono fun _ hs => chart_phase_hasDerivAt w hΗ i hs)
    have hGerm : γ =ᶠ[𝓝 t] η := by
      filter_upwards [hPair, hΓnear, hΗnear] with s hEq hΓs hΗs
      exact (e.left_inv hΓs).symm.trans ((congrArg (fun q : ℂ => e.symm q)
        (congrArg Prod.fst hEq)).trans (e.left_inv hΗs))
    show ∀ᶠ s in 𝓝 t, s ∈ S
    filter_upwards [hGerm, eventually_eventually_nhds.2 hGerm] with s hEq hNear
    refine ⟨hEq, fun j _ => ?_⟩
    have hSame : γ =ᶠ[𝓝 s] η := hNear
    have hD := (hSame.fun_comp (A.chart j)).fderiv_eq (𝕜 := ℝ)
    exact congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) hD
  have hClosed : IsClosed S := isClosed_of_closure_subset fun t ht => by
    have hPosition : γ t = η t := closure_minimal (fun _ hs => hs.1) (isClosed_eq hΓ.1 hΗ.1) ht
    refine ⟨hPosition, fun i hΓi => ?_⟩
    have hΗi : η t ∈ (A.chart i).source := hPosition ▸ hΓi
    let U := (γ ⁻¹' (A.chart i).source) ∩ (η ⁻¹' (A.chart i).source)
    have hΓopen := (A.chart i).open_source.preimage hΓ.1
    have hΗopen := (A.chart i).open_source.preimage hΗ.1
    have htClosure : t ∈ closure (U ∩ S) :=
      (hΓopen.inter hΗopen).inter_closure ⟨⟨hΓi, hΗi⟩, ht⟩
    haveI : NeBot (𝓝[U ∩ S] t) := mem_closure_iff_nhdsWithin_neBot.mp htClosure
    have hΓcontOn : ContinuousOn (vel γ i) (γ ⁻¹' (A.chart i).source) :=
      ((hΓ.2 i).1.continuousOn_fderiv_of_isOpen hΓopen (by simp)).clm_apply continuousOn_const
    have hΗcontOn : ContinuousOn (vel η i) (η ⁻¹' (A.chart i).source) :=
      ((hΗ.2 i).1.continuousOn_fderiv_of_isOpen hΗopen (by simp)).clm_apply continuousOn_const
    have hΓcont := hΓcontOn.continuousAt (hΓopen.mem_nhds hΓi)
    have hΗcont := hΗcontOn.continuousAt (hΗopen.mem_nhds hΗi)
    have hNear : ∀ᶠ s in 𝓝[U ∩ S] t, s ∈ U ∩ S := self_mem_nhdsWithin
    have hEq : vel γ i =ᶠ[𝓝[U ∩ S] t] vel η i :=
      hNear.mono fun _ hs => hs.2.2 i hs.1.1
    exact tendsto_nhds_unique_of_eventuallyEq hΓcont.continuousWithinAt hΗcont.continuousWithinAt hEq
  have h0 : (0 : ℝ) ∈ S := by
    have hEq := hΓ0.trans hΗ0.symm
    refine ⟨hEq, fun i hi => ?_⟩
    have hΓC : IsC1Curve A γ := ⟨hΓ.1, fun j => (hΓ.2 j).1.of_le (by simp)⟩
    have hΗC : IsC1Curve A η := ⟨hΗ.1, fun j => (hΗ.2 j).1.of_le (by simp)⟩
    have hp := chartIndex_mem A p
    have hΓi : γ 0 ∈ (A.chart (chartIndex A p)).source := hΓ0.symm ▸ hp
    have hΗi : η 0 ∈ (A.chart (chartIndex A p)).source := hΗ0.symm ▸ hp
    have hΗj : η 0 ∈ (A.chart i).source := hEq ▸ hi
    change fderiv ℝ ((A.chart i) ∘ γ) 0 1 = fderiv ℝ ((A.chart i) ∘ η) 0 1
    rw [chart_velocity_transition hΓC hΓi hi, chart_velocity_transition hΗC hΗi hΗj,
      hΓv, hΗv, hΓ0, hΗ0]
  have hAll : S = univ := (show IsClopen S from ⟨hClosed, hOpen⟩).eq_univ ⟨0, h0⟩
  funext t
  have ht : t ∈ S := hAll.symm ▸ mem_univ t
  exact ht.1

/-- The original equation is geodesically complete in the exact uniqueness
sense used to define the original exponential map. -/
theorem original_geodesicallyComplete [CompactSpace M] (hw : SmoothWeight M w) : GeodesicallyComplete w := by
  intro p v
  obtain ⟨γ, hγ⟩ := exists_original_initial_geodesic w hw p v
  exact ⟨γ, hγ, fun _ hη => original_initial_geodesic_unique w hw hη hγ⟩

end WP.V5.Geometry.ConformalNormal.MetricConstruction
