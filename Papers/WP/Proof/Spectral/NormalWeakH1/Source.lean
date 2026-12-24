import Papers.WP.Proof.Spectral.NormalWeakH1.WeakSpan
import Papers.WP.Proof.External.Classical.CompactNormalWeakH1Density
import Papers.WP.Proof.External.Classical.ClosedSurfaceLocalAnalysis

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped Topology
namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Spectral.NetLowCount
open WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- Source-facing generic weak-H1 count supplier: exact ordinary local
analysis and individual density are internally supplied. All finite-family
smoothing/dimension/Rayleigh/no-additive counting is OWN. -/
theorem bounded_geometry_weak_low_family_bound
    (K eps : ℝ) (hK : 0 ≤ K) (heps : 0 < eps) :
    ∃ C s0 : ℝ, 0 < C ∧ 0 < s0 ∧
      ∀ (X : ProperPointedMeasured) [CompactSpace X] [ConnectedSpace X]
        (G : SmoothRealization X),
        (∀ i z, letI := G.charts
          z∈(G.atlas.chart i).target → |localCurvature G.weight i z| ≤ K) →
        (letI := G.charts; ENNReal.ofReal eps < globalInjectivityRadius G.weight) →
        ∀ {I : Type} [Fintype I] (f : I→X→ℝ) (dx dy : I→ℕ→Plane→ℝ)
          (hw : ∀ i, HasWeakH1Gradient X G.toConformalRealization (f i) (dx i) (dy i)),
          Orthonormal ℝ (fun i=>weakMassColumn X G.toConformalRealization (f i) (dx i) (dy i) (hw i)) →
          ∀ s∈Ioc (0:ℝ) s0,
            (∀ c : EuclideanSpace ℝ I,
              ‖finiteSynthesis (fun i=>weakGradientColumn X G.toConformalRealization (f i) (dx i) (dy i) (hw i)) c‖^2 ≤
                s*‖finiteSynthesis (fun i=>weakMassColumn X G.toConformalRealization (f i) (dx i) (dy i) (hw i)) c‖^2) →
            ((Fintype.card I-1:ℕ):ℝ) ≤ C*(X.measure univ).toReal*Real.sqrt s := by
  exact normal_weak_low_family_bound WP.Geometry.Classical.compact_normal_weak_h1_density
    WP.Geometry.Classical.closed_surface_local_analysis.1 K eps hK heps

end WP.V5.Spectral.NormalWeakH1
