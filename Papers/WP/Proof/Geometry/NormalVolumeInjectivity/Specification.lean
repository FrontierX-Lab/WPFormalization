import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.NPSTarget

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped ENNReal
namespace WP.V5.Geometry.ConformalNormal.VolumeInjectivity
open WP.V5.MeasuredGeometry

/-- Area of the radius-r disk in the two-dimensional constant-curvature
model of curvature -K, for K>0. -/
def negativeModelDiskArea (K r : ℝ) : ℝ :=
  2*Real.pi*(Real.cosh (Real.sqrt K*r)-1)/K

/-- CGT4.7(i) at its observation point, with r0=s=r and lower volume v. -/
def cgtRadiusBound (K r v : ℝ) : ℝ :=
  (r/2)/(1+negativeModelDiskArea K (2*r)/v)

/-- ONE uninhabited ordinary comparison target. It quantifies only over
the EXISTING same-metric/area smooth normal realization. The new paper's
local charts, source noncollapse and uniform source injectivity are NOT
inputs or fields of this generic target. -/
def CompactVolumeInjectivityTarget : Prop :=
  ∀K r v : ℝ, 0 < K → 0 < r → 0 < v → 8*r*Real.sqrt K < Real.pi →
    ∀(X : ProperPointedMeasured)(G : SmoothRealization X),
      CompactSpace X → ConnectedSpace X →
      (letI := G.charts
        ∀p : X, |gaussianCurvature G.weight p| ≤ K) →
      ∀p : X, ENNReal.ofReal v ≤ X.measure (Metric.ball p r) →
        letI := G.charts
        ENNReal.ofReal (cgtRadiusBound K r v) ≤ injectivityRadius G.weight p

lemma cgtRadiusBound_positive (K r v : ℝ) (hK : 0 < K) (hr : 0 < r) (hv : 0 < v) :
    0 < cgtRadiusBound K r v := by
  have hmodel : 0 ≤ negativeModelDiskArea K (2*r) := by
    unfold negativeModelDiskArea
    have hc : 0 ≤ Real.cosh (Real.sqrt K*(2*r))-1 :=
      sub_nonneg.mpr (Real.one_le_cosh _)
    exact div_nonneg (mul_nonneg (by positivity) hc) hK.le
  unfold cgtRadiusBound
  exact div_pos (half_pos hr) (by positivity)
end WP.V5.Geometry.ConformalNormal.VolumeInjectivity
