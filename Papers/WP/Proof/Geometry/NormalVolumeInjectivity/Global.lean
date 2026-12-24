import Papers.WP.Proof.External.Classical.CompactVolumeInjectivity

noncomputable section
set_option autoImplicit false
namespace WP.V5.Geometry.ConformalNormal.VolumeInjectivity
open WP.V5.MeasuredGeometry Set Metric MeasureTheory
open scoped ENNReal

/-- Taking the infimum in the ORIGINAL computed injectivity radius.
This normal comparison consumer does not assert source noncollapse. -/
theorem compact_global_injectivity_lower (K r v : ℝ) (hK : 0<K) (hr : 0<r) (hv : 0<v)
    (hsmall : 8*r*Real.sqrt K<Real.pi) (X : ProperPointedMeasured) (G : SmoothRealization X)
    (hcompact : CompactSpace X) (hconn : ConnectedSpace X)
    (hcurv : letI := G.charts; ∀p : X, |gaussianCurvature G.weight p|≤K)
    (hvolume : ∀p : X, ENNReal.ofReal v≤X.measure (ball p r)) :
    letI := G.charts
    ENNReal.ofReal (cgtRadiusBound K r v)≤globalInjectivityRadius G.weight := by
  let := G.charts
  exact le_iInf fun p => Classical.compact_volume_injectivity_comparison
    K r v hK hr hv hsmall X G hcompact hconn hcurv p (hvolume p)

/-- A strict positive radius is obtained by halving the SAME explicit
CGT lower bound, rather than claiming strictness of an infimum. -/
theorem compact_global_injectivity_strict (K r v : ℝ) (hK : 0<K) (hr : 0<r) (hv : 0<v)
    (hsmall : 8*r*Real.sqrt K<Real.pi) (X : ProperPointedMeasured) (G : SmoothRealization X)
    (hcompact : CompactSpace X) (hconn : ConnectedSpace X)
    (hcurv : letI := G.charts; ∀p : X, |gaussianCurvature G.weight p|≤K)
    (hvolume : ∀p : X, ENNReal.ofReal v≤X.measure (ball p r)) :
    letI := G.charts
    0<cgtRadiusBound K r v/2 ∧
      ENNReal.ofReal (cgtRadiusBound K r v/2)<globalInjectivityRadius G.weight := by
  have hc := cgtRadiusBound_positive K r v hK hr hv
  refine ⟨half_pos hc,?_⟩
  apply lt_of_lt_of_le ?_ (compact_global_injectivity_lower K r v hK hr hv hsmall X G hcompact hconn hcurv hvolume)
  exact (ENNReal.ofReal_lt_ofReal_iff hc).mpr (by linarith)
end WP.V5.Geometry.ConformalNormal.VolumeInjectivity
