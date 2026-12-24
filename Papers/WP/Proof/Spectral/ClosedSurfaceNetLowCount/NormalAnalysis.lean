import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.Averages
import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.NPSTarget

/-! Exact normal quantities and UNINHABITED classical analysis targets.
No geometry/count theorem is postulated or inhabited in this file. -/
noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped NNReal ENNReal Topology Manifold ContDiff
namespace WP.V5.Spectral.NetLowCount
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal

def IsSmoothRealFunction (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X → ℝ) : Prop := by
  letI := G.charts
  exact Continuous f ∧ ∀ i : ℕ,
    ContDiffOn ℝ ∞ (fun z : ℂ => f ((G.atlas.chart i).symm z)) (G.atlas.chart i).target

/-- The real Euclidean coordinate derivatives; the weight is not differentiated. -/
def realChartDerivative (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X → ℝ) (i : ℕ) (z v : ℂ) : ℝ := by
  letI := G.charts
  exact fderiv ℝ (fun z : ℂ => f ((G.atlas.chart i).symm z)) z v

/-- Actual tensor gradient pairing for w|dz|², not a free energy functional. -/
def gradientPairDensity (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f g : X → ℝ) (p : X) : ℝ := by
  letI := G.charts
  let i := chartIndex G.atlas p
  let z := (G.atlas.chart i) p
  exact (realChartDerivative X G f i z 1 * realChartDerivative X G g i z 1 +
    realChartDerivative X G f i z Complex.I * realChartDerivative X G g i z Complex.I) /
      pointWeight G.weight p

/-- Positive Laplacian −w⁻¹ Delta_Euclidean in the SAME actual conformal chart. -/
def positiveLaplacianValue (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X → ℝ) (p : X) : ℝ := by
  letI := G.charts
  let i := chartIndex G.atlas p
  let z := (G.atlas.chart i) p
  exact -euclideanLaplacian (fun q : ℂ => f ((G.atlas.chart i).symm q)) z /
    pointWeight G.weight p

/-- Nonnegativity follows from the computed tensor and its positive weight. -/
theorem gradientPairDensity_self_nonneg (X : ProperPointedMeasured)
    (G : ConformalRealization X) (f : X→ℝ) (p : X) :
    0≤gradientPairDensity X G f f p := by
  let := G.charts
  dsimp [gradientPairDensity]
  apply div_nonneg
  · exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  · exact (pointWeight_pos G.weight p).le

/-- UNINHABITED target: standard local noncollapse/volume upper bounds and
Poincare on small actual metric balls. No net/spectral/count conclusion. -/
def UniformLocalAnalysisTarget : Prop :=
  ∀ K eps : ℝ, 0 ≤ K → 0 < eps →
    ∃ r : ℝ≥0, ∃ v V A : ℝ, 0<r ∧ 0<v ∧ 0<V ∧ 0<A ∧ 5*(r:ℝ)<eps ∧
      ∀ (X : ProperPointedMeasured) [CompactSpace X] [ConnectedSpace X]
        (G : SmoothRealization X),
        (∀ i z, letI := G.charts
          z ∈ (G.atlas.chart i).target → |localCurvature G.weight i z| ≤ K) →
        (letI := G.charts; ENNReal.ofReal eps < globalInjectivityRadius G.weight) →
        ∀ (a : ℝ≥0), 0<a → a≤5*r → ∀ p : X,
          ENNReal.ofReal (v*(a:ℝ)^2) ≤ X.measure (ball p (a:ℝ)) ∧
          X.measure (ball p (a:ℝ)) ≤ ENNReal.ofReal (V*(a:ℝ)^2) ∧
          ∀ f : C(X,ℝ), IsSmoothRealFunction X G.toConformalRealization f →
            Integrable (gradientPairDensity X G.toConformalRealization f f) X.measure ∧
            (∫ q in ball p (a:ℝ), (f q-ballMean X.measure a p f)^2 ∂X.measure) ≤
              A*(a:ℝ)^2 *
                (∫ q in ball p (a:ℝ), gradientPairDensity X G.toConformalRealization f f q
                  ∂X.measure)

/-- UNINHABITED target: ordinary compact boundaryless conformal Green identity
on actual derived area. Integrability is explicit, so Bochner totalization
cannot make a divergent energy or PDE identity look proved. -/
def CompactConformalGreenTarget : Prop :=
  ∀ (X : ProperPointedMeasured) [CompactSpace X] (G : ConformalRealization X)
    (f g : X → ℝ), IsSmoothRealFunction X G f → IsSmoothRealFunction X G g →
      Integrable (gradientPairDensity X G f g) X.measure ∧
      Integrable (fun p => f p * positiveLaplacianValue X G g p) X.measure ∧
      (∫ p, gradientPairDensity X G f g p ∂X.measure) =
        ∫ p, f p * positiveLaplacianValue X G g p ∂X.measure

end WP.V5.Spectral.NetLowCount
