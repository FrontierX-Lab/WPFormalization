import Papers.WP.Proof.Geometry.ConformalMetricConstruction.GeodesicGermGluing
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.UniformGermExtension

noncomputable section
set_option autoImplicit false
open Filter Function Metric Set
open scoped ContDiff Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

/-- The position germ of a solution of the original first-order equation,
with the bound measured in the original physical speed. -/
def OriginalBoundedGeodesicAt (S : ℝ) (γ : ℝ → M) (t : ℝ) : Prop :=
  ∃ (i : ℕ) (α : ℝ → ℂ × ℂ), ContDiffAt ℝ ∞ α t ∧ ∀ᶠ s in 𝓝 t,
    (α s).1 ∈ (A.chart i).target ∧ γ s = (A.chart i).symm (α s).1 ∧
    HasDerivAt α (chartGeodesicSpray w i (α s)) s ∧
    coordinateSpeed w i (α s).1 (α s).2 ≤ S

private theorem boundedGeodesicAt_congr {S : ℝ} {γ η : ℝ → M} {t : ℝ}
    (hEq : η =ᶠ[𝓝 t] γ) (hγ : OriginalBoundedGeodesicAt w S γ t) :
    OriginalBoundedGeodesicAt w S η t := by
  obtain ⟨i, α, hSmooth, hα⟩ := hγ
  refine ⟨i, α, hSmooth, ?_⟩
  filter_upwards [hEq, hα] with s hs h
  exact ⟨h.1, hs.trans h.2.1, h.2.2⟩

private theorem geodesicCurve_of_boundedGerms (hw : SmoothWeight M w) {S : ℝ} {γ : ℝ → M}
    (hγ : ∀ t, OriginalBoundedGeodesicAt w S γ t) : IsGeodesicCurve w γ := by
  have hContinuous : Continuous γ := continuous_iff_continuousAt.mpr fun t => by
    obtain ⟨i, α, hSmooth, hα⟩ := hγ t
    have hIn := hα.self_of_nhds.1
    have hInv := (A.chart i).symm.continuousOn.continuousAt ((A.chart i).open_target.mem_nhds hIn)
    have hComposite : ContinuousAt (fun s => (A.chart i).symm (α s).1) t :=
      ContinuousAt.comp' (f := fun s => (α s).1) hInv hSmooth.fst.continuousAt
    exact hComposite.congr_of_eventuallyEq (hα.mono fun _ hs => hs.2.1)
  have hInChart (j : ℕ) (t : ℝ) (ht : γ t ∈ (A.chart j).source) :
      let z := (A.chart j) ∘ γ
      ContDiffAt ℝ ∞ z t ∧
        fderiv ℝ (fun s => fderiv ℝ z s 1) t 1 =
          geodesicAcceleration w j (z t) (fderiv ℝ z t 1) := by
    intro z
    obtain ⟨i, α, hSmooth, hα⟩ := hγ t
    let T := (A.chart i).symm.trans (A.chart j)
    let β (s : ℝ) := (T (α s).1, deriv T (α s).1 * (α s).2)
    have hOverlap : (α t).1 ∈ T.source := by
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨hα.self_of_nhds.1, ?_⟩
      change (A.chart i).symm (α t).1 ∈ (A.chart j).source
      rw [← hα.self_of_nhds.2.1]
      exact ht
    have hOpen : ∀ᶠ s in 𝓝 t, (α s).1 ∈ T.source :=
      hSmooth.fst.continuousAt.preimage_mem_nhds (T.open_source.mem_nhds hOverlap)
    have hTransition : ContDiffAt ℝ ∞ (T : ℂ → ℂ) (α t).1 :=
      (((analytic_chart_transition (A := A) i j).restrict_scalars ℝ).of_le
        (by simp : (⊤ : ℕ∞) ≤ (ω : ℕ∞ω))).contDiffAt (T.open_source.mem_nhds hOverlap)
    have hβ : ∀ᶠ s in 𝓝 t, HasDerivAt β (chartGeodesicSpray w j (β s)) s := by
      filter_upwards [hOpen, hα] with s hs ha
      exact hasDerivAt_chartGeodesicSpray_transition w hw i j hs ha.2.2.1
    have hPosition : z =ᶠ[𝓝 t] fun s => (β s).1 := by
      filter_upwards [hα] with s hs
      change (A.chart j) (γ s) = (A.chart j) ((A.chart i).symm (α s).1)
      rw [hs.2.1]
    have hVelocity : (fun s => fderiv ℝ z s 1) =ᶠ[𝓝 t] fun s => (β s).2 := by
      filter_upwards [hβ, eventually_eventually_nhds.2 hPosition] with s hD hEq
      have hFirst : HasDerivAt z (β s).2 s :=
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s hD).congr_of_eventuallyEq hEq
      simpa using congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) hFirst.hasFDerivAt.fderiv
    have hβSmooth : ContDiffAt ℝ ∞ (fun s => (β s).1) t := by
      change ContDiffAt ℝ ∞ ((T : ℂ → ℂ) ∘ fun s : ℝ => (α s).1) t
      exact hTransition.comp t hSmooth.fst
    refine ⟨hβSmooth.congr_of_eventuallyEq hPosition, ?_⟩
    have hSecond : HasDerivAt (fun s => fderiv ℝ z s 1)
        (geodesicAcceleration w j (z t) (fderiv ℝ z t 1)) t := by
      have hv : fderiv ℝ z t 1 = (β t).2 := hVelocity.self_of_nhds
      rw [hPosition.self_of_nhds, hv]
      exact ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t
        hβ.self_of_nhds).congr_of_eventuallyEq hVelocity
    simpa using congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) hSecond.hasFDerivAt.fderiv
  exact ⟨hContinuous, fun j => ⟨fun t ht => (hInChart j t ht).1.contDiffWithinAt,
    fun t ht => (hInChart j t ht).2⟩⟩

private theorem extend_bounded_geodesicAt (hw : SmoothWeight M w) {S τ : ℝ} (hτ : 0 < τ)
    (hUniform : ∀ (p : M) (i : ℕ), p ∈ (A.chart i).source → ∀ v : ℂ,
      coordinateSpeed w i ((A.chart i) p) v ≤ S →
      ∃ j : ℕ, p ∈ (A.chart j).source ∧ ∃ α : ℝ → ℂ × ℂ,
        α 0 = ((A.chart j) p, deriv ((A.chart i).symm.trans (A.chart j)) ((A.chart i) p) * v) ∧
        ContDiffOn ℝ ∞ α (ball 0 τ) ∧ ∀ t ∈ ball 0 τ, (α t).1 ∈ (A.chart j).target ∧
          HasDerivAt α (chartGeodesicSpray w j (α t)) t ∧
          coordinateSpeed w j (α t).1 (α t).2 = coordinateSpeed w i ((A.chart i) p) v)
    (γ : ℝ → M) (t : ℝ) (hγ : OriginalBoundedGeodesicAt w S γ t) :
    ∃ η, η =ᶠ[𝓝 t] γ ∧ ∀ s ∈ Ioo (t - τ) (t + τ), OriginalBoundedGeodesicAt w S η s := by
  obtain ⟨i, α, _, hα⟩ := hγ
  obtain ⟨hIn, hPoint, _, hSpeed⟩ := hα.self_of_nhds
  have hp : γ t ∈ (A.chart i).source := by
    rw [hPoint]
    exact (A.chart i).map_target hIn
  have hCoordinate : (A.chart i) (γ t) = (α t).1 := by
    rw [hPoint, (A.chart i).right_inv hIn]
  have hBound : coordinateSpeed w i ((A.chart i) (γ t)) (α t).2 ≤ S := by
    rwa [hCoordinate]
  obtain ⟨j, hj, β, hβ0, hβSmooth, hβ⟩ := hUniform (γ t) i hp (α t).2 hBound
  let βShift (u : ℝ) := β (u - t)
  let η (u : ℝ) := (A.chart j).symm (βShift u).1
  have hShift (u : ℝ) (hu : u ∈ Ioo (t - τ) (t + τ)) :
      (βShift u).1 ∈ (A.chart j).target ∧ HasDerivAt βShift (chartGeodesicSpray w j (βShift u)) u ∧
      coordinateSpeed w j (βShift u).1 (βShift u).2 ≤ S ∧ ContDiffAt ℝ ∞ βShift u := by
    have huBall : u - t ∈ ball (0 : ℝ) τ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨hTarget, hD, hPhysical⟩ := hβ (u - t) huBall
    have hSub : HasDerivAt (fun s : ℝ => s - t) 1 u := (hasDerivAt_id u).sub_const t
    have hSubSmooth : ContDiffAt ℝ ∞ (fun s : ℝ => s - t) u := contDiffAt_id.sub contDiffAt_const
    exact ⟨hTarget, by simpa only [βShift, Function.comp_def, one_smul] using hD.scomp u hSub, hPhysical.le.trans hBound,
      (hβSmooth.contDiffAt (isOpen_ball.mem_nhds huBall)).comp u hSubSmooth⟩
  have hSeam : t ∈ Ioo (t - τ) (t + τ) := ⟨by linarith, by linarith⟩
  have hSeamNear : ∀ᶠ u in 𝓝 t, u ∈ Ioo (t - τ) (t + τ) :=
    Ioo_mem_nhds hSeam.1 hSeam.2
  have hOverlap : (α t).1 ∈ ((A.chart i).symm.trans (A.chart j)).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hIn, ?_⟩
    change (A.chart i).symm (α t).1 ∈ (A.chart j).source
    rwa [← hPoint]
  have hInit : βShift t = (((A.chart i).symm.trans (A.chart j)) (α t).1,
      deriv ((A.chart i).symm.trans (A.chart j)) (α t).1 * (α t).2) := by
    change β (t - t) = _
    rw [sub_self, hβ0, hCoordinate, hPoint]
    rfl
  have hGlue := original_chartGeodesic_germs_glue w hw i j α βShift t hOverlap hInit
    (hα.mono fun _ hs => hs.2.2.1) (hSeamNear.mono fun u hu => (hShift u hu).2.1)
  refine ⟨η, hGlue.symm.trans (hα.mono fun _ hs => hs.2.1.symm), fun u hu => ⟨j, βShift,
    (hShift u hu).2.2.2, ?_⟩⟩
  filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs
  obtain ⟨hZ, hD, hB, _⟩ := hShift s hs
  exact ⟨hZ, rfl, hD, hB⟩

/-- A bounded germ on the compact original surface extends on all of ℝ.
The extension keeps the original position germ and satisfies the original
second-order equation in every actual chart. -/
theorem exists_global_original_geodesic_of_bounded_germ [CompactSpace M] (hw : SmoothWeight M w)
    {S : ℝ} (hS : 0 ≤ S) (γ₀ : ℝ → M) (h₀ : OriginalBoundedGeodesicAt w S γ₀ 0) :
    ∃ γ, γ =ᶠ[𝓝 0] γ₀ ∧ IsGeodesicCurve w γ := by
  obtain ⟨τ, hτ, hUniform⟩ := uniform_original_geodesic_germs w hw hS
  obtain ⟨γ, hEq, hγ⟩ := global_of_uniform_germ_extension (OriginalBoundedGeodesicAt w S)
    (boundedGeodesicAt_congr w) hτ (extend_bounded_geodesicAt w hw hτ hUniform) γ₀ h₀
  exact ⟨γ, hEq, geodesicCurve_of_boundedGerms w hw hγ⟩

/-- Every position and velocity in its original selected chart has a solution
of the original geodesic equation on the whole real time axis. -/
theorem exists_original_initial_geodesic [CompactSpace M] (hw : SmoothWeight M w)
    (p : M) (v : ℂ) : ∃ γ : ℝ → M, InitialGeodesic w p v γ := by
  let i := chartIndex A p
  let e := A.chart i
  have hi : p ∈ e.source := chartIndex_mem A p
  let S := coordinateSpeed w i (e p) v
  have hS : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  obtain ⟨τ, hτ, hUniform⟩ := uniform_original_geodesic_germs w hw hS
  obtain ⟨j, hj, β, hβ0, hβSmooth, hβ⟩ := hUniform p i hi v le_rfl
  let seed (s : ℝ) := (A.chart j).symm (β s).1
  have hNear : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ ball (0 : ℝ) τ := ball_mem_nhds 0 hτ
  have hSeed : OriginalBoundedGeodesicAt w S seed 0 := by
    refine ⟨j, β, hβSmooth.contDiffAt hNear, ?_⟩
    filter_upwards [hNear] with s hs
    obtain ⟨hTarget, hDeriv, hSpeed⟩ := hβ s hs
    exact ⟨hTarget, rfl, hDeriv, hSpeed.le⟩
  obtain ⟨Γ, hAgrees, hGeodesic⟩ := exists_global_original_geodesic_of_bounded_germ w hw hS seed hSeed
  have hPoint : Γ 0 = p := by
    rw [hAgrees.self_of_nhds]
    change (A.chart j).symm (β 0).1 = p
    rw [hβ0]
    exact (A.chart j).left_inv hj
  obtain ⟨z, u, hz0, hu0, hα⟩ := exists_chartGeodesic_germ w hw i (e.map_source hi) v
  let α (s : ℝ) := (z s, u s)
  have hα0 : α 0 = (e p, v) := Prod.ext hz0 hu0
  have hOverlap : (α 0).1 ∈ (e.symm.trans (A.chart j)).source := by
    rw [hα0, OpenPartialHomeomorph.trans_source]
    refine ⟨e.map_source hi, ?_⟩
    change e.symm (e p) ∈ (A.chart j).source
    rwa [e.left_inv hi]
  have hInitial : β 0 = ((e.symm.trans (A.chart j)) (α 0).1,
      deriv (e.symm.trans (A.chart j)) (α 0).1 * (α 0).2) := by
    rw [hβ0, hα0]
    change ((A.chart j) p, _) = ((A.chart j) (e.symm (e p)), _)
    rw [e.left_inv hi]
  have hGlue := original_chartGeodesic_germs_glue w hw i j α β 0 hOverlap hInitial
    (hα.mono fun s hs => hs.2.1.prodMk hs.2.2) (hNear.mono fun s hs => (hβ s hs).2.1)
  have hChart : (e ∘ Γ) =ᶠ[𝓝 (0 : ℝ)] z := by
    filter_upwards [hAgrees, hGlue, hα] with s hs hSame hOld
    calc
      e (Γ s) = e ((A.chart j).symm (β s).1) := congrArg e hs
      _ = e (e.symm (z s)) := congrArg e hSame.symm
      _ = z s := e.right_inv hOld.1
  have hDeriv : HasDerivAt (e ∘ Γ) v 0 := by
    rw [← hu0]
    exact hα.self_of_nhds.2.1.congr_of_eventuallyEq hChart
  refine ⟨Γ, hGeodesic, hPoint, ?_⟩
  simpa using congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) hDeriv.hasFDerivAt.fderiv

end WP.V5.Geometry.ConformalNormal.MetricConstruction
