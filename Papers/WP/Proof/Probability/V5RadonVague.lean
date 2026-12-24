import Papers.WP.Proof.Probability.PointMeasureDefinitions
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! Actual nonnegative locally finite Radon measures, including normalized
noninteger counting measures. The topology is defined by all C_c integrals.
The signed locally finite total-variation extension is deliberately not replaced
by Mathlib's globally finite SignedMeasure. -/
noncomputable section
namespace WP.Probability
open MeasureTheory Set Filter
open scoped Topology CompactlySupported NNReal

variable (E : Type*) [TopologicalSpace E] [MeasurableSpace E]

structure LocallyFiniteRadonMeasure where
  toMeasure : Measure E
  locallyFinite : IsLocallyFiniteMeasure toMeasure
  regular : Measure.Regular toMeasure

namespace LocallyFiniteRadonMeasure
instance (μ : LocallyFiniteRadonMeasure E) : IsLocallyFiniteMeasure μ.toMeasure := μ.locallyFinite
instance (μ : LocallyFiniteRadonMeasure E) : Measure.Regular μ.toMeasure := μ.regular

instance : TopologicalSpace (LocallyFiniteRadonMeasure E) :=
  TopologicalSpace.induced
    (fun μ : LocallyFiniteRadonMeasure E =>
      fun φ : C_c(E, ℝ) => ∫ x, φ x ∂μ.toMeasure) inferInstance

instance : MeasurableSpace (LocallyFiniteRadonMeasure E) := borel (LocallyFiniteRadonMeasure E)
instance : BorelSpace (LocallyFiniteRadonMeasure E) := ⟨rfl⟩

/-- Inclusion of the existing actual counting-measure carrier. -/
def ofPointMeasure (ξ : PointMeasure E) : LocallyFiniteRadonMeasure E where
  toMeasure := ξ.toMeasure
  locallyFinite := ξ.locallyFinite
  regular := ξ.regular

/-- Noninteger nonnegative normalization remains a genuine Radon measure. -/
def scale (c : ℝ≥0) (μ : LocallyFiniteRadonMeasure E) : LocallyFiniteRadonMeasure E where
  toMeasure := c • μ.toMeasure
  locallyFinite := inferInstance
  regular := inferInstance

/-- The actual C_c-induced uniformity, with the same induced vague topology. -/
abbrev vagueUniformSpace : UniformSpace (LocallyFiniteRadonMeasure E) :=
  UniformSpace.comap
    (fun μ : LocallyFiniteRadonMeasure E =>
      fun φ : C_c(E, ℝ) => ∫ x, φ x ∂μ.toMeasure) inferInstance

theorem vagueUniformSpace_topology :
    (vagueUniformSpace E).toTopologicalSpace =
      inferInstanceAs (TopologicalSpace (LocallyFiniteRadonMeasure E)) := rfl

/-- Metric-free convergence in probability in the actual vague uniformity. -/
def VagueInProbabilityUniform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → LocallyFiniteRadonMeasure E) (Z : Ω → LocallyFiniteRadonMeasure E) : Prop :=
  ∀ V ∈ (vagueUniformSpace E).uniformity,
    Tendsto (fun n => P {ω | (X n ω, Z ω) ∉ V}) atTop (𝓝 0)

/-- Varying probability spaces are valid for a deterministic target. -/
def VagueInProbabilityToConstantUniform {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : (n : ℕ) → Ω n → LocallyFiniteRadonMeasure E)
    (ν : LocallyFiniteRadonMeasure E) : Prop :=
  ∀ V ∈ (vagueUniformSpace E).uniformity,
    Tendsto (fun n => P n {ω | (X n ω, ν) ∉ V}) atTop (𝓝 0)

/-- The actual vague topology, not a count-vector topology. -/
def VagueConverges {ι : Type*} (l : Filter ι)
    (μ : ι → LocallyFiniteRadonMeasure E) (ν : LocallyFiniteRadonMeasure E) : Prop :=
  Tendsto μ l (𝓝 ν)

/-- Almost-sure convergence uses the actual vague topology along sample paths. -/
def VagueAlmostSurely {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → LocallyFiniteRadonMeasure E) (Z : Ω → LocallyFiniteRadonMeasure E) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))

/-- Standard weak convergence of the full measure-valued laws; source spaces may vary. -/
def VagueLawConverges {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ωlimit : Type*} [MeasurableSpace Ωlimit]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : (n : ℕ) → Ω n → LocallyFiniteRadonMeasure E)
    (Q : Measure Ωlimit) [IsProbabilityMeasure Q] (Z : Ωlimit → LocallyFiniteRadonMeasure E) : Prop :=
  LawConverges P X Q Z

/-- Compact-test convergence in probability on a common source. In the lcsc
setting its identification with a compatible vague metric remains a separate
statement; this definition is not silently assigned that unproved equivalence. -/
def VagueInProbabilityByTests {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → LocallyFiniteRadonMeasure E)
    (Z : Ω → LocallyFiniteRadonMeasure E) : Prop :=
  ∀ φ : C_c(E, ℝ),
    TendstoInMeasure P (fun n ω => ∫ x, φ x ∂(X n ω).toMeasure) atTop
      (fun ω => ∫ x, φ x ∂(Z ω).toMeasure)

/-- Varying-source version for a deterministic limit. No random limit is put
on probability spaces on which it was never defined. -/
def VagueInProbabilityToConstantByTests {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → LocallyFiniteRadonMeasure E)
    (ν : LocallyFiniteRadonMeasure E) : Prop :=
  ∀ φ : C_c(E, ℝ), ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => P n {ω |
      ε ≤ |(∫ x, φ x ∂(X n ω).toMeasure) - ∫ x, φ x ∂ν.toMeasure|})
      atTop (𝓝 0)
end LocallyFiniteRadonMeasure

end WP.Probability
