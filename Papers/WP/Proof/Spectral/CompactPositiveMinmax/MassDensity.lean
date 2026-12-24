import Papers.WP.Proof.Spectral.CompactPositiveMinmax.FormGraph
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Metric Set
open scoped ContDiff ENat Manifold Topology

namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry WP.V5.Spectral.NetLowCount

variable (X : ProperPointedMeasured) [CompactSpace X] (G : ConformalRealization X)

/-- The smooth subspace for the original atlas is uniformly dense among real
continuous functions on the same compact carrier. -/
theorem normal_smooth_continuous_dense : Dense {f : C(X, ℝ) | IsSmoothRealFunction X G f} := by
  let _ := G.charts
  let _ := G.analytic
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ X := isManifold_real_of_complex_analytic
  apply Metric.dense_iff.2
  intro f ε hε
  obtain ⟨g, hApprox, _⟩ := f.continuous.exists_contMDiff_approx 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
    (ε := fun _ => ε) continuous_const (fun _ => hε)
  let g' : C(X, ℝ) := ⟨g.val, g.property.continuous⟩
  refine ⟨g', ?_, smooth_real_function_of_contMDiff X G g.property⟩
  exact (ContinuousMap.dist_lt_iff hε).2 hApprox

/-- Compactly measured continuous approximation and the actual smooth atlas
make the original mass map dense in its original L² space. -/
theorem compactNormalMass_denseRange : DenseRange (compactNormalMass X G) := by
  classical
  let L : C(X, ℝ) →L[ℝ] SurfaceL2 X := ContinuousMap.toLp 2 X.measure ℝ
  have hCont : DenseRange L := ContinuousMap.toLp_denseRange ℝ X.measure ℝ (by simp)
  have hImage : range L ⊆ closure (range (compactNormalMass X G)) := by
    rintro _ ⟨f, rfl⟩
    refine closure_mono ?_ <| mem_closure_image L.continuous.continuousAt (normal_smooth_continuous_dense X G f)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨compactSmoothForm X G ⟨g, hg⟩, rfl⟩
  intro u
  exact closure_minimal hImage isClosed_closure (hCont u)

end WP.V5.Spectral.NormalWeakH1
