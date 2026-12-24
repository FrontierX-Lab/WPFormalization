import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.Area

/-! Ordinary length and exponential definitions, all from the SAME atlas
weights. Existence/uniqueness and equivalence with the usual Riemannian
construction are separate normal background obligations, not inhabitants
provided by this file. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace WP.V5.Geometry.ConformalNormal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M}

def IsC1Curve (A : CountableAtlas M) (γ : ℝ → M) : Prop :=
  Continuous γ ∧ ∀ i, ContDiffOn ℝ 1 ((A.chart i) ∘ γ) (γ ⁻¹' (A.chart i).source)

def curveSpeed (w : AtlasWeight M A) (γ : ℝ → M) (t : ℝ) : ℝ :=
  let i := chartIndex A (γ t)
  coordinateSpeed w i ((A.chart i) (γ t))
    (fderiv ℝ ((A.chart i) ∘ γ) t (1 : ℝ))

def curveLength (w : AtlasWeight M A) (γ : ℝ → M) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (curveSpeed w γ t)

/-- Infimum over genuine globally defined C1 curves with these endpoints.
No arbitrary distance function is stored. -/
def intrinsicEDist (w : AtlasWeight M A) (p q : M) : ℝ≥0∞ :=
  ⨅ γ : ℝ → M, ⨅ (_h : IsC1Curve A γ), ⨅ (_hp : γ 0 = p), ⨅ (_hq : γ 1 = q),
    curveLength w γ

def halfLogWeight (w : AtlasWeight M A) (i : ℕ) (z : ℂ) : ℝ :=
  Real.log (w.weight i z) / 2

def localGradient (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z (1 : ℂ) : ℂ) + (fderiv ℝ f z Complex.I : ℂ) * Complex.I

/-- The genuine conformal Christoffel expression for w |dz|^2:
z'' = |z'|^2 grad(log w/2) - 2 D(log w/2)[z'] z'. -/
def geodesicAcceleration (w : AtlasWeight M A) (i : ℕ) (z v : ℂ) : ℂ :=
  ‖v‖ ^ 2 • localGradient (halfLogWeight w i) z -
    (2 * fderiv ℝ (halfLogWeight w i) z v) • v

def IsGeodesicCurve (w : AtlasWeight M A) (γ : ℝ → M) : Prop :=
  Continuous γ ∧ ∀ i,
    ContDiffOn ℝ ∞ ((A.chart i) ∘ γ) (γ ⁻¹' (A.chart i).source) ∧
    ∀ t, γ t ∈ (A.chart i).source →
      fderiv ℝ (fun s => fderiv ℝ ((A.chart i) ∘ γ) s (1 : ℝ)) t (1 : ℝ) =
        geodesicAcceleration w i ((A.chart i) (γ t))
          (fderiv ℝ ((A.chart i) ∘ γ) t (1 : ℝ))

def InitialGeodesic (w : AtlasWeight M A) (p : M) (v : ℂ) (γ : ℝ → M) : Prop :=
  IsGeodesicCurve w γ ∧ γ 0 = p ∧
    fderiv ℝ ((A.chart (chartIndex A p)) ∘ γ) 0 (1 : ℝ) = v

/-- Standard complete geodesic ODE realization. This is a normal theory
specification with an explicit ODE, not a supplied exp/inj value. -/
def GeodesicallyComplete (w : AtlasWeight M A) : Prop :=
  ∀ p : M, ∀ v : ℂ, ∃! γ : ℝ → M, InitialGeodesic w p v γ

/-- Totalized actual ODE endpoint. Under GeodesicallyComplete the chosen
curve is unique; no independent exponential map can be selected. -/
def exponential (w : AtlasWeight M A) (p : M) (v : ℂ) : M := by
  classical
  exact if h : ∃ γ : ℝ → M, InitialGeodesic w p v γ then (Classical.choose h) 1 else p

def tangentBall (w : AtlasWeight M A) (p : M) (r : ℝ) : TopologicalSpace.Opens ℂ :=
  ⟨Metric.ball 0 (r / Real.sqrt (pointWeight w p)), Metric.isOpen_ball⟩

/-- The standard normal radius requires a REAL smooth diffeomorphism,
not only injectivity of an arbitrary map. Its ball uses the same tensor. -/
def IsNormalRadius (w : AtlasWeight M A) (p : M) (r : ℝ) : Prop :=
  0 < r ∧ ∃ U : TopologicalSpace.Opens M,
    ∃ e : (tangentBall w p r) ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ U,
      ∀ v : tangentBall w p r, (e v : M) = exponential w p v

def injectivityRadius (w : AtlasWeight M A) (p : M) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ t : ℝ, r = ENNReal.ofReal t ∧ IsNormalRadius w p t}

def globalInjectivityRadius (w : AtlasWeight M A) : ℝ≥0∞ :=
  ⨅ p : M, injectivityRadius w p

end WP.V5.Geometry.ConformalNormal
