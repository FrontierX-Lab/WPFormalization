module

public import Papers.WP.Proof.Analysis.CauchyJump.LocalizedResolvent

@[expose] public section

noncomputable section
open Set
open scoped Distributions

namespace WP.V5.Task2.CriticalMoving.CauchyJump

abbrev distributionSupport (T : SupportDistribution) :=
  Distribution.dsupport (fun φ : SupportTest ↦ T φ)

abbrev resolventDomain (T : SupportDistribution) :=
  (Complex.ofReal '' distributionSupport T)ᶜ

/-- A test for the resolvent which equals one near the original support and
whose closed support misses the pole. -/
structure ResolventCutoff (T : SupportDistribution) (v : ℂ) where
  test : SupportTest
  neighborhood : Set ℝ
  isOpen_neighborhood : IsOpen neighborhood
  contains_support : distributionSupport T ⊆ neighborhood
  equal_one : ∀ x ∈ neighborhood, test x = 1
  misses_pole : ∀ x ∈ tsupport test, v ≠ (x : ℂ)

theorem resolventCutoff_nonempty (T : SupportDistribution)
    (hT : IsCompact (distributionSupport T)) {v : ℂ} (hv : v ∈ resolventDomain T) :
    Nonempty (ResolventCutoff T v) := by
  let W : Set ℝ := {x | v ≠ (x : ℂ)}
  have hW : IsOpen W := (isClosed_eq continuous_const Complex.continuous_ofReal).isOpen_compl
  have hTW : distributionSupport T ⊆ W := by
    intro x hx heq
    exact hv ⟨x, hx, heq.symm⟩
  obtain ⟨χ, hχ, U, hU, hTU, hOne⟩ := exists_localized_real_test hT hW hTW
  exact ⟨⟨χ, U, hU, hTU, hOne, fun x hx ↦ hχ hx⟩⟩

def ResolventCutoff.pairing {T : SupportDistribution} {v : ℂ}
    (cut : ResolventCutoff T v) : ℂ :=
  T (localizedResolvent cut.test v Complex.reCLM cut.misses_pole) +
    Complex.I * T (localizedResolvent cut.test v Complex.imCLM cut.misses_pole)

theorem ResolventCutoff.pairing_eq {T : SupportDistribution} {v : ℂ}
    (χ ψ : ResolventCutoff T v) : χ.pairing = ψ.pairing := by
  have h (l : ℂ →L[ℝ] ℝ) := localizedResolvent_pairing_eq T v l χ.test ψ.test
    χ.misses_pole ψ.misses_pole χ.isOpen_neighborhood ψ.isOpen_neighborhood
    χ.contains_support ψ.contains_support χ.equal_one ψ.equal_one
  rw [ResolventCutoff.pairing, ResolventCutoff.pairing, h Complex.reCLM, h Complex.imCLM]

/-- The literal resolvent transform of the original compact distribution. -/
def cauchyTransform (T : SupportDistribution) (hT : IsCompact (distributionSupport T))
    (v : ℂ) : ℂ := by
  classical
  exact if hv : v ∈ resolventDomain T then (resolventCutoff_nonempty T hT hv).some.pairing else 0

theorem cauchyTransform_eq_pairing (T : SupportDistribution)
    (hT : IsCompact (distributionSupport T)) {v : ℂ} (hv : v ∈ resolventDomain T)
    (χ : ResolventCutoff T v) : cauchyTransform T hT v = χ.pairing := by
  classical
  rw [cauchyTransform, dif_pos hv]
  exact ResolventCutoff.pairing_eq _ _

/-- Exact original cutoff and real/imaginary resolvent representation. -/
theorem cauchyTransform_representation (T : SupportDistribution)
    (hT : IsCompact (distributionSupport T)) :
    ∀ v : ℂ, v ∈ resolventDomain T →
      ∃ χ R I : SupportTest,
        (∃ U : Set ℝ, IsOpen U ∧ distributionSupport T ⊆ U ∧ ∀ x ∈ U, χ x = 1) ∧
        (∀ x : ℝ, R x = χ x * ((v - (x : ℂ))⁻¹).re ∧
          I x = χ x * ((v - (x : ℂ))⁻¹).im) ∧
        cauchyTransform T hT v = T R + Complex.I * T I := by
  intro v hv
  obtain ⟨χ⟩ := resolventCutoff_nonempty T hT hv
  refine ⟨χ.test, localizedResolvent χ.test v Complex.reCLM χ.misses_pole,
    localizedResolvent χ.test v Complex.imCLM χ.misses_pole,
    ⟨χ.neighborhood, χ.isOpen_neighborhood, χ.contains_support, χ.equal_one⟩,
    fun x ↦ ⟨rfl, rfl⟩, ?_⟩
  exact cauchyTransform_eq_pairing T hT hv χ

end WP.V5.Task2.CriticalMoving.CauchyJump
