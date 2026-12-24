import Papers.WP.Proof.Probability.GenericVagueLocalization
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.Maps.Basic

noncomputable section

namespace WP.Probability

open MeasureTheory Filter Set Topology
open scoped _root_.Topology ENNReal NNReal CompactlySupported

variable (E : Type*) [TopologicalSpace E] [MeasurableSpace E]
  [BorelSpace E] [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]

def genericVagueCutoff (n : ℕ) : C_c(E, ℝ) :=
  Classical.choose (exists_genericVagueCutoff ((CompactExhaustion.choice E).isCompact n))

theorem genericVagueCutoff_nonneg (n : ℕ) : ∀ x, 0 ≤ genericVagueCutoff E n x :=
  (Classical.choose_spec (exists_genericVagueCutoff
    ((CompactExhaustion.choice E).isCompact n))).1

theorem genericVagueCutoff_one (n : ℕ) :
    EqOn (genericVagueCutoff E n) 1 (CompactExhaustion.choice E n) :=
  (Classical.choose_spec (exists_genericVagueCutoff
    ((CompactExhaustion.choice E).isCompact n))).2

theorem genericVagueLocalization_supported (χ : C_c(E, ℝ)) (ξ : PointMeasure E) :
    (genericVagueLocalization χ ξ : Measure E) (tsupport χ)ᶜ = 0 := by
  rw [genericVagueLocalization_toMeasure,
    withDensity_apply _ (isClosed_tsupport χ).measurableSet.compl]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem (isClosed_tsupport χ).measurableSet.compl] with x hx
  have hz : χ x = 0 := by
    by_contra hn
    exact hx (subset_tsupport χ hn)
  simp [hz]

abbrev GenericVagueCoordinate (n : ℕ) :=
  {μ : FiniteMeasure E // (μ : Measure E) (tsupport (genericVagueCutoff E n))ᶜ = 0}

def genericCompactVagueCoordinates (ξ : PointMeasure E) :
    (n : ℕ) → GenericVagueCoordinate E n :=
  fun n => ⟨genericVagueLocalization (genericVagueCutoff E n) ξ,
    genericVagueLocalization_supported E (genericVagueCutoff E n) ξ⟩

theorem genericCompactVagueCoordinates_continuous :
    Continuous (genericCompactVagueCoordinates E) := by
  apply continuous_pi
  intro n
  exact (genericVagueLocalization_continuous (genericVagueCutoff E n)
    (genericVagueCutoff_nonneg E n)).subtype_mk _

theorem compactTest_supported_in_exhaustion (f : C_c(E, ℝ)) :
    ∃ n : ℕ, Function.support f ⊆ CompactExhaustion.choice E n := by
  obtain ⟨n, hn⟩ := (CompactExhaustion.choice E).exists_superset_of_isCompact f.hasCompactSupport
  exact ⟨n, (subset_tsupport f).trans hn⟩

def genericCompactTestCoordinate (f : C_c(E, ℝ)) : ℕ :=
  Classical.choose (compactTest_supported_in_exhaustion E f)

theorem genericCompactTestCoordinate_support (f : C_c(E, ℝ)) :
    Function.support f ⊆ CompactExhaustion.choice E (genericCompactTestCoordinate E f) :=
  Classical.choose_spec (compactTest_supported_in_exhaustion E f)

def genericRecoverCompactTests (p : (n : ℕ) → GenericVagueCoordinate E n) : C_c(E, ℝ) → ℝ :=
  fun f => ∫ x, f x ∂((p (genericCompactTestCoordinate E f)).val : Measure E)

theorem genericRecoverCompactTests_continuous : Continuous (genericRecoverCompactTests E) := by
  apply continuous_pi
  intro f
  exact (FiniteMeasure.continuous_integral_boundedContinuousFunction
    f.toBoundedContinuousFunction).comp
    (continuous_subtype_val.comp (continuous_apply (genericCompactTestCoordinate E f)))

theorem genericRecoverCompactTests_coordinates (ξ : PointMeasure E) (f : C_c(E, ℝ)) :
    genericRecoverCompactTests E (genericCompactVagueCoordinates E ξ) f =
      ∫ x, f x ∂ξ.toMeasure := by
  apply genericVagueLocalization_integral_eq
    (genericVagueCutoff E (genericCompactTestCoordinate E f)) (genericVagueCutoff_nonneg E _) f
  exact (genericVagueCutoff_one E _).mono (genericCompactTestCoordinate_support E f)

theorem genericCompactVagueCoordinates_isInducing :
    IsInducing (genericCompactVagueCoordinates E) := by
  apply IsInducing.of_comp (genericCompactVagueCoordinates_continuous E)
    (genericRecoverCompactTests_continuous E)
  have he : genericRecoverCompactTests E ∘ genericCompactVagueCoordinates E =
      (fun ξ : PointMeasure E => fun f : C_c(E, ℝ) => ∫ x, f x ∂ξ.toMeasure) := by
    funext ξ f
    exact genericRecoverCompactTests_coordinates E ξ f
  rw [he]
  exact ⟨rfl⟩

theorem genericCompactVagueCoordinates_injective :
    Function.Injective (genericCompactVagueCoordinates E) := by
  intro ξ η h
  have hm : ξ.toMeasure = η.toMeasure := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    have he := congrArg (fun p => genericRecoverCompactTests E p f) h
    simpa only [genericRecoverCompactTests_coordinates] using he
  cases ξ
  cases η
  simpa using hm

theorem genericCompactVagueCoordinates_isEmbedding :
    IsEmbedding (genericCompactVagueCoordinates E) :=
  ⟨genericCompactVagueCoordinates_isInducing E, genericCompactVagueCoordinates_injective E⟩

end WP.Probability
