import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.Geodesics
import Papers.WP.Proof.Geometry.MeasuredTopologyDefinitions
import Papers.WP.Proof.Topology.StandardOrientableGenus
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! An uninhabited normal geometric target.  Metric, area, curvature and
injectivity are tied to explicit common coordinate definitions.  No WP,
BC-limit, random-mixture, recurrence or other paper conclusion is a field.
The stronger measured-class convergence is a faithful special case of the
metric pointed-GH theorem, with its normal forgetful/volume dictionary still
to be supplied by classical theory. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal BoundedContinuousFunction
namespace WP.V5.Geometry.ConformalNormal
open WP.V5.MeasuredGeometry

/-- A compatible complex atlas and positive metric weight realizing the
ACTUAL metric and area already present in the measured-space representative.
The measure equation binds it to the constructed density, so there is no
free volume parameter. These are ordinary normal realization data only. -/
structure ConformalRealization (X : ProperPointedMeasured) where
  charts : ChartedSpace ℂ X
  analytic : letI := charts; IsManifold 𝓘(ℂ, ℂ) ω X
  atlas : letI := charts; CountableAtlas X
  weight : letI := charts; AtlasWeight X atlas
  metric_eq : letI := charts
    ∀ p q : X, ENNReal.ofReal (dist p q) = intrinsicEDist weight p q
  area_eq : letI := charts; X.measure = areaMeasure weight

structure SmoothRealization (X : ProperPointedMeasured) extends ConformalRealization X where
  smooth : letI := charts; SmoothWeight X weight
  complete_geodesics : letI := charts; GeodesicallyComplete weight

def reroot (X : ProperPointedMeasured) (p : X) : ProperPointedMeasured where
  toPointedMeasured := {X.toPointedMeasured with root := p}
  proper := X.proper
  locallyFinite := X.locallyFinite

/-- This is the actual uniform NEW-area root measure, not a supplied law. -/
def areaRootLaw (X : ProperPointedMeasured) : Measure ProperGHP :=
  Measure.map (fun p : X => toProperGHP (reroot X p)) ((X.measure univ)⁻¹ • X.measure)

def puncturedPlane : TopologicalSpace.Opens ℂ :=
  ⟨{z | z ≠ 0}, isOpen_ne⟩

/-- The complex structure must realize the SAME metric and area.  A bare
homeomorphism to the plane cannot satisfy this predicate by itself. -/
def ParabolicClass (c : ProperGHP) : Prop :=
  ∃ X : ProperPointedMeasured, toProperGHP X = c ∧
    ∃ G : ConformalRealization X,
      letI := G.charts
      Nonempty (X ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ ℂ) ∨
        Nonempty (X ≃ₘ⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ puncturedPlane)

/-- NPS1.4's sphere case, with an explicit whole sphere PairModel and
computed normal quantities.  This PROP is only a specification: no leaf,
SOR, inhabitant, or actual modified sphere is provided. -/
def NPSUniformSphereGHPTargetAtBound (K : ℝ) : Prop :=
  ∀ (S : ℕ → ProperPointedMeasured) (G : ∀ i, SmoothRealization (S i)),
    (∀ i, CompactSpace (S i)) →
    (∀ i, Nonempty (WP.Topology.StandardOrientable.PairModel (S i) ∅ 0 0)) →
    (∀ i, Measurable (fun p : S i => toProperGHP (reroot (S i) p))) →
    (∀ i, 0 < (S i).measure univ ∧ (S i).measure univ ≠ (⊤ : ℝ≥0∞)) →
    (∀ i j z, letI := (G i).charts
      z ∈ ((G i).atlas.chart j).target → |localCurvature (G i).weight j z| ≤ K) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ i, letI := (G i).charts
      ENNReal.ofReal ε < globalInjectivityRadius (G i).weight) →
    Tendsto (fun i => ((S i).measure univ).toReal) atTop atTop →
    ∀ mu : ProbabilityMeasure ProperGHP,
      (∀ f : ProperGHP →ᵇ ℝ,
        Tendsto (fun i => ∫ c, f c ∂areaRootLaw (S i)) atTop
          (𝓝 (∫ c, f c ∂(mu : Measure ProperGHP)))) →
      ∀ᵐ c ∂(mu : Measure ProperGHP), ParabolicClass c

/-- The unit-curvature normalization originally used in the NPS statement. -/
abbrev NPSUniformSphereGHPTarget : Prop := NPSUniformSphereGHPTargetAtBound 1

/-- The pointed measured form of bounded-geometry compactness for
closed smooth surfaces with their own Riemannian area. -/
def UniformClosedSurfaceGHPCompactnessTarget : Prop :=
  ∀ K ε : ℝ, 0 < K → 0 < ε →
    ∃ J : Set ProperGHP, IsCompact J ∧
      ∀ (X : ProperPointedMeasured) (G : SmoothRealization X), CompactSpace X →
        (∀ j z, letI := G.charts
          z ∈ (G.atlas.chart j).target → |localCurvature G.weight j z| ≤ K) →
        (letI := G.charts; ENNReal.ofReal ε < globalInjectivityRadius G.weight) →
        toProperGHP X ∈ J

end WP.V5.Geometry.ConformalNormal
