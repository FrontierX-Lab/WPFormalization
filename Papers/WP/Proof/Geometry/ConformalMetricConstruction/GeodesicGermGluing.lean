import Papers.WP.Proof.Geometry.ConformalMetricConstruction.UniformGeodesicGerms

noncomputable section
set_option autoImplicit false
open Filter Metric Set
open scoped ContDiff Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

/-- Two actual chart solutions at a time seam with the same transported
position and velocity agree as surface germs in the original manifold. -/
theorem original_chartGeodesic_germs_glue (hw : SmoothWeight M w) (i j : ℕ)
    (α β : ℝ → ℂ × ℂ) (t₀ : ℝ)
    (ht : (α t₀).1 ∈ ((A.chart i).symm.trans (A.chart j)).source)
    (hInitial : β t₀ = (((A.chart i).symm.trans (A.chart j)) (α t₀).1,
      deriv ((A.chart i).symm.trans (A.chart j)) (α t₀).1 * (α t₀).2))
    (hα : ∀ᶠ t in 𝓝 t₀, HasDerivAt α (chartGeodesicSpray w i (α t)) t)
    (hβ : ∀ᶠ t in 𝓝 t₀, HasDerivAt β (chartGeodesicSpray w j (β t)) t) :
    (fun t => (A.chart i).symm (α t).1) =ᶠ[𝓝 t₀] (fun t => (A.chart j).symm (β t).1) := by
  let e := A.chart i
  let e' := A.chart j
  let T := e.symm.trans e'
  let α' (t : ℝ) : ℂ × ℂ := (T (α t).1, deriv T (α t).1 * (α t).2)
  have hCont : ContinuousAt (fun t => (α t).1) t₀ :=
    continuous_fst.continuousAt.comp (hα.self_of_nhds).continuousAt
  have hNear : ∀ᶠ t in 𝓝 t₀, (α t).1 ∈ T.source := hCont.preimage_mem_nhds (T.open_source.mem_nhds ht)
  have hDeriv' : ∀ᶠ t in 𝓝 t₀, HasDerivAt α' (chartGeodesicSpray w j (α' t)) t := by
    filter_upwards [hNear, hα] with t ht h
    exact hasDerivAt_chartGeodesicSpray_transition w hw i j ht h
  have hDest : (α' t₀).1 ∈ e'.target := e'.map_source (OpenPartialHomeomorph.trans_source e.symm e' ▸ ht).2
  have hEq : α' =ᶠ[𝓝 t₀] β := chartGeodesic_germ_unique w hw j hInitial.symm hDest hDeriv' hβ
  filter_upwards [hNear, hEq] with t ht h
  have ht' : e.symm (α t).1 ∈ e'.source := (OpenPartialHomeomorph.trans_source e.symm e' ▸ ht).2
  rw [← h]
  change e.symm (α t).1 = e'.symm (e' (e.symm (α t).1))
  exact (e'.left_inv ht').symm

end WP.V5.Geometry.ConformalNormal.MetricConstruction
