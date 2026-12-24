import Papers.WP.Proof.Local.V5FiniteFactorial
import Papers.WP.Proof.Local.BallBorel.Words
import Papers.WP.Proof.Local.Representation.FrameRooting
import Papers.WP.Proof.Local.TupleIntegral.FrameConfiguration
import Papers.WP.Proof.Local.SamplingFamily.Source
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-! Author revision W: literal zero-order factorial kernels and normalized
actual frame integrals. No density, positive-order geometry or limit claim. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators ENNReal
universe u v
namespace WP.V5.Local.Factorial.ZeroOrder
open WP.V5.Local.Factorial WP.V5.Local.Factorial.InversionProof

variable {α : Type u} [MeasurableSpace α]

theorem orderedFactorialMeasure_zero (q : Configuration α) :
    orderedFactorialMeasure q 0 = Measure.dirac (fun i : Fin 0 => Fin.elim0 i) := by
  classical
  unfold orderedFactorialMeasure
  have he (t : {t : Fin 0 → q.atoms // Function.Injective t}) :
      (fun i => (t.val i).val) = (fun i : Fin 0 => Fin.elim0 i) := by
    ext i
    exact Fin.elim0 i
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ]
  have hc : Fintype.card {t : Fin 0 → q.atoms // Function.Injective t} = 1 := by
    simpa using orderedTuple_card q.atoms 0
  rw [hc, one_nsmul]

theorem expectedFactorialMeasure_zero (ν : Measure (Configuration α)) :
    expectedFactorialMeasure ν 0 =
      ν univ • Measure.dirac (fun i : Fin 0 => Fin.elim0 i) := by
  unfold expectedFactorialMeasure
  simp_rw [orderedFactorialMeasure_zero]
  exact Measure.bind_const

theorem expectedFactorialMeasure_zero_of_probability (ν : Measure (Configuration α))
    [IsProbabilityMeasure ν] :
    expectedFactorialMeasure ν 0 = Measure.dirac (fun i : Fin 0 => Fin.elim0 i) := by
  rw [expectedFactorialMeasure_zero, measure_univ, one_smul]

theorem zero_factorial_integral [StandardBorelSpace α] (q : Configuration α)
    (f : (Fin 0 → α) → ℝ) :
    (∫ a, f a ∂orderedFactorialMeasure q 0) = f (fun i => Fin.elim0 i) := by
  rw [orderedFactorialMeasure_zero, integral_dirac]

open WP.V5.Local.Representation

theorem normalized_frame_zero_eval (Γ : CofiniteSurfaceGroup) (c : ℝ) :
    (∫ _fr : FrameBundle Γ.val, c ∂normalizedFrameMeasure Γ.val) = c := by
  let := normalizedFrameMeasure_isProbability Γ
  simp

theorem frame_zero_area_eval (Γ : CofiniteSurfaceGroup) (c : ℝ) :
    ((area Γ.val univ)⁻¹).toReal * (∫ _fr : FrameBundle Γ.val, c ∂frameMeasure Γ.val) = c := by
  have h := normalized_frame_zero_eval Γ c
  rw [normalizedFrameMeasure, integral_smul_measure, smul_eq_mul] at h
  exact h

theorem normalized_frame_factorial_zero_eval (Γ : CofiniteSurfaceGroup) (R : ℝ)
    (f : (Fin 0 → WP.V5.Local.PSL2) → ℝ) :
    (∫ fr : FrameBundle Γ.val, (∫ a, f a ∂orderedFactorialMeasure
      (WP.V5.Local.TupleIntegral.frameConfiguration Γ.val R fr) 0)
      ∂normalizedFrameMeasure Γ.val) = f (fun i => Fin.elim0 i) := by
  simp_rw [zero_factorial_integral]
  exact normalized_frame_zero_eval Γ _

theorem expectedFactorialMeasure_zero_independent (ν μ : Measure (Configuration α))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    expectedFactorialMeasure ν 0 = expectedFactorialMeasure μ 0 := by
  rw [expectedFactorialMeasure_zero_of_probability, expectedFactorialMeasure_zero_of_probability]

theorem zero_factorial_variance_and_covariance [StandardBorelSpace α]
    (ν : Measure (Configuration α)) [IsProbabilityMeasure ν]
    (f : (Fin 0 → α) → ℝ) (Z : Configuration α → ℝ) :
    ProbabilityTheory.variance (fun q => ∫ a, f a ∂orderedFactorialMeasure q 0) ν = 0 ∧
    ProbabilityTheory.covariance (fun q => ∫ a, f a ∂orderedFactorialMeasure q 0) Z ν = 0 ∧
    ProbabilityTheory.covariance Z (fun q => ∫ a, f a ∂orderedFactorialMeasure q 0) ν = 0 := by
  simp_rw [zero_factorial_integral]
  constructor
  · simp [ProbabilityTheory.variance, ProbabilityTheory.evariance]
  · exact ⟨ProbabilityTheory.covariance_const_left _, ProbabilityTheory.covariance_const_right _⟩

end WP.V5.Local.Factorial.ZeroOrder

namespace WP.V5.Local.TupleIntegral.ZeroOrder
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Factorial
open WP.V5.Local.Factorial.ZeroOrder WP.External WP.External.HyperbolicPacking

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,u} Ppsi}
  {H : HyperbolicCurveGeometry.{0,u,v} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

theorem source_prelimit_factorial_zero (B : SourceBundle A hcomplete)
    (g n : ℕ) (hs : WP.Stable g n) (R : ℝ)
    (hpos : G.wpMeasure g n (fun _ => 0) univ ≠ 0) :
    prelimitFactorialMeasure B g n hs R 0 = Measure.dirac (fun i : Fin 0 => Fin.elim0 i) := by
  let := wpConfigurationLaw_isProbability B (SamplingFamily.primitiveSamplingMeasurability B)
    g n hs R hpos
  exact expectedFactorialMeasure_zero_of_probability _

end WP.V5.Local.TupleIntegral.ZeroOrder

namespace WP.V5.Local.BallBorel.ZeroOrder
open WP.V5.Local.Factorial
variable {G : Type u} [Group G]

theorem generatedGroup_one (q : Configuration G) : 1 ∈ generatedGroup q :=
  Subgroup.one_mem _

theorem generatedGroup_empty : generatedGroup (emptyConfiguration : Configuration G) = ⊥ := by
  simp [generatedGroup, emptyConfiguration]

end WP.V5.Local.BallBorel.ZeroOrder
