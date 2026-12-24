import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.NormalAnalysis
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.ActualEnergyTargets

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped NNReal ENNReal Topology Manifold ContDiff
namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Spectral.NetLowCount
open WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- The existing REAL product coordinates, not an assertion that its max norm
is the Euclidean complex norm. Its Lebesgue measure is the standard product. -/
def planePoint (p : Plane) : ℂ := ⟨p.1,p.2⟩

def coordinateDomain (X : ProperPointedMeasured) (G : ConformalRealization X) (i : ℕ) : Set Plane := by
  letI := G.charts
  exact planePoint ⁻¹' (G.atlas.chart i).target

def coordinateFunction (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X→ℝ) (i : ℕ) (p : Plane) : ℝ := by
  letI := G.charts
  exact f ((G.atlas.chart i).symm (planePoint p))

/-- Explicit local L2, using actual compact subsets of the same open chart. -/
def LocallySquareIntegrable (Omega : Set Plane) (f : Plane→ℝ) : Prop :=
  ∀ K : Set Plane, IsCompact K → K ⊆ Omega → MemLp f 2 (volume.restrict K)

/-- Component of the actual cotangent gradient, normalized by sqrt(w).
The weight and first-chart index are the ORIGINAL normal4 definitions. -/
def weakComponent (X : ProperPointedMeasured) (G : ConformalRealization X)
    (d : ℕ→Plane→ℝ) (p : X) : ℝ := by
  letI := G.charts
  let i := chartIndex G.atlas p
  let z := (G.atlas.chart i) p
  exact d i (z.re,z.im) / Real.sqrt (pointWeight G.weight p)

/-- Standard chart-distributional H1 on the SAME actual measured surface.
No extension, approximation, energy bound, count or minmax is a field.
The supplied derivative representatives are allowed to differ on null sets. -/
def HasWeakH1Gradient (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X→ℝ) (dx dy : ℕ→Plane→ℝ) : Prop :=
  MemLp f 2 X.measure ∧
  MemLp (weakComponent X G dx) 2 X.measure ∧
  MemLp (weakComponent X G dy) 2 X.measure ∧
  ∀ i : ℕ,
    LocallySquareIntegrable (coordinateDomain X G i) (coordinateFunction X G f i) ∧
    LocallySquareIntegrable (coordinateDomain X G i) (dx i) ∧
    LocallySquareIntegrable (coordinateDomain X G i) (dy i) ∧
    WeakGradientOn (coordinateDomain X G i)
      (fun p=>(coordinateFunction X G f i p:ℂ))
      (fun p=>(dx i p:ℂ)) (fun p=>(dy i p:ℂ))

/-- Literal computed weak energy, no independent quadratic form is supplied. -/
def weakEnergy (X : ProperPointedMeasured) (G : ConformalRealization X)
    (dx dy : ℕ→Plane→ℝ) : ℝ :=
  ∫ p, (weakComponent X G dx p)^2+(weakComponent X G dy p)^2 ∂X.measure

/-- The normal H1 definition gives a genuine finite-energy integral;
Bochner totalization cannot fake an infinite-energy function. -/
theorem weak_energy_integrable (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X→ℝ) (dx dy : ℕ→Plane→ℝ) (h : HasWeakH1Gradient X G f dx dy) :
    Integrable (fun p => (weakComponent X G dx p)^2+(weakComponent X G dy p)^2) X.measure :=
  h.2.1.integrable_sq.add h.2.2.1.integrable_sq

theorem weak_energy_nonneg (X : ProperPointedMeasured) (G : ConformalRealization X)
    (dx dy : ℕ→Plane→ℝ) : 0 ≤ weakEnergy X G dx dy :=
  integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Actual smooth derivative representative in exactly the original coordinates. -/
def strongChartX (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X→ℝ) (i : ℕ) (p : Plane) : ℝ :=
  realChartDerivative X G f i (planePoint p) 1

def strongChartY (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X→ℝ) (i : ℕ) (p : Plane) : ℝ :=
  realChartDerivative X G f i (planePoint p) Complex.I

/-- The new gradient coding has exactly the SAME normal4 energy density. -/
theorem strong_energy_density (X : ProperPointedMeasured) (G : ConformalRealization X)
    (f : X→ℝ) (p : X) :
    gradientPairDensity X G f f p =
      (weakComponent X G (strongChartX X G f) p)^2+
      (weakComponent X G (strongChartY X G f) p)^2 := by
  let := G.charts
  have hw := pointWeight_pos G.weight p
  have hs := Real.sq_sqrt hw.le
  have hn := (Real.sqrt_pos.mpr hw).ne'
  dsimp only [gradientPairDensity,weakComponent,strongChartX,strongChartY,planePoint]
  simp only [Complex.eta]
  field_simp
  nlinarith

end WP.V5.Spectral.NormalWeakH1
