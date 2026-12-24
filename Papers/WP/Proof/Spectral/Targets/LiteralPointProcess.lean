import Papers.WP.Proof.Spectral.Joint.WPJointObservables
import Papers.WP.Proof.Probability.V5PointMeasureStatements
import Papers.WP.Proof.Statements.V5.DenseGeometry.Parameters

/-! Point-process packaging certificates concern ONLY the specified actual
measure. They contain no count estimate, limiting law, mean or trace conclusion.
This module does not identify the abstract G.wpMeasure with actual WP volume. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.Next
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology CompactlySupported
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Task2.CriticalMoving.Joint

variable (E : Type*) [TopologicalSpace E] [MeasurableSpace E]

/-- Ordinary counting/Radon properties of one already fixed measure. -/
structure CountingCertificate (μ : Measure E) : Prop where
  locallyFinite : IsLocallyFiniteMeasure μ
  regular : Measure.Regular μ
  integerOnRelCompact : ∀ B : Set E, MeasurableSet B → IsCompact (closure B) →
    ∃ n : ℕ, μ B = (n : ℝ≥0∞)

def packageMeasure (μ : Measure E) (h : CountingCertificate E μ) : WP.Probability.PointMeasure E :=
  ⟨μ, h.locallyFinite, h.regular, h.integerOnRelCompact⟩

@[simp] theorem packageMeasure_toMeasure (μ : Measure E) (h : CountingCertificate E μ) :
    (packageMeasure E μ h).toMeasure = μ := rfl

section Actual
universe u
variable {Ω : Type u} {group : Ω → SurfaceGroup} (F : LiftedFamily group)

abbrev LowCountingCertificate := ∀ X : Ω,
  CountingCertificate ActualOperator.LowEnergy (actualLowVariable F X)

def actualLowPoint (C : LowCountingCertificate F) (X : Ω) :
    WP.Probability.PointMeasure ActualOperator.LowEnergy :=
  packageMeasure _ (actualLowVariable F X) (C X)

/-- Scaling uses the actual explicit source A_g, never a supplied energy map. -/
def scaleEnergy (a : ℝ) (ha : 0 ≤ a) (lam : ActualOperator.LowEnergy) : ℝ≥0 :=
  ⟨a * lam.val, mul_nonneg ha lam.property.1⟩

theorem supercriticalScale_nonnegative (P : WP.PsiTheory) (g n : ℕ) :
    0 ≤ WP.V5.DenseGeometry.supercriticalScale P g n := by
  unfold WP.V5.DenseGeometry.supercriticalScale WP.V5.DenseGeometry.physicalP
  positivity

def actualScaledMeasure (P : WP.PsiTheory) (g n : ℕ) (X : Ω) : Measure ℝ≥0 :=
  (actualLowVariable F X).map
    (scaleEnergy (WP.V5.DenseGeometry.supercriticalScale P g n)
      (supercriticalScale_nonnegative P g n))

abbrev ScaledCountingCertificate (P : WP.PsiTheory) (g n : ℕ) :=
  ∀ X : Ω, CountingCertificate ℝ≥0 (actualScaledMeasure F P g n X)

def actualScaledPoint (P : WP.PsiTheory) (g n : ℕ)
    (C : ScaledCountingCertificate F P g n) (X : Ω) : WP.Probability.PointMeasure ℝ≥0 :=
  packageMeasure _ (actualScaledMeasure F P g n X) (C X)

end Actual

/-- Genuine compact-test convergence of expected measures. Integrability is
a conclusion, so a nonintegrable Bochner integral cannot silently become zero. -/
def MeanVagueLimit {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (Ξ : ∀ i, Ω i → WP.Probability.PointMeasure E)
    (ν : Measure E) : Prop :=
  ∀ f : C_c(E, ℝ),
    (∀ i, Integrable (fun X => ∫ x, f x ∂(Ξ i X).toMeasure) (μ i)) ∧
    Tendsto (fun i => ∫ X, (∫ x, f x ∂(Ξ i X).toMeasure) ∂μ i) atTop
      (nhds (∫ x, f x ∂ν))

def FiniteWindowMeanLimit {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (Ξ : ∀ i, Ω i → WP.Probability.PointMeasure E)
    (ν : Measure E) : Prop :=
  ∀ B : WP.Probability.RelCompactBorelWindow E, ν (frontier B.carrier) = 0 →
    (∀ i, Integrable (fun X => ((Ξ i X).toMeasure B.carrier).toReal) (μ i)) ∧
    Tendsto (fun i => ∫ X, ((Ξ i X).toMeasure B.carrier).toReal ∂μ i) atTop
      (nhds ((ν B.carrier).toReal))

end WP.V5.Task2.CriticalMoving.Next
