import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.KernelMeasurability
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.Cylinders

/-! Independent BC existence input and explicitly pending representation lemmas.
These fix only the ordinary finite Boltzmann law
and one-ended LEAF-rooted tree. No finite/infinite RN, TV comparison, growing
prefix, surface, area-root tilt, or scaling limit is a Source field. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common
open MeasureTheory Set
open scoped ENNReal

/-- The ordinary Markov law is pinned by ALL its literal finite cylinders.
The trajectory contains the complete finite side tree at every step. -/
structure ClassicalSpineSource (θ₀ : SpineType) where
  probability : Measure (Spine θ₀.val)
  isProbability : IsProbabilityMeasure probability
  cylinders : ∀ h,
    probability.map (fun ω => takePrefix h ω.val) = prefixMeasure h θ₀.val

instance (θ₀ : SpineType) (S : ClassicalSpineSource θ₀) :
    IsProbabilityMeasure S.probability := S.isProbability

theorem measurable_takePrefix (h : ℕ) : Measurable (takePrefix h) := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_pi_apply i.val

theorem measurable_spinePrefix (θ₀ : SpineType) (h : ℕ) :
    Measurable (fun ω : Spine θ₀.val => takePrefix h ω.val) :=
  (measurable_takePrefix h).comp measurable_subtype_coe

/-- BC §4.3 open-angle cells differ from the older weak-child-type cells only
by coordinate hyperplanes. Incoming θ=0 remains allowed, and a nil tree has
unit zero-dimensional cell mass. This exact representation lemma remains project
proof work, not a theorem quoted verbatim from BC. -/
theorem cellMeasure_eq_strict (θ : ℝ) (s : Shape) :
    cellMeasure θ s = (angleVolume s).restrict {x | StrictAdmissible θ s x} := by
  exact WP.V5.Brownian.BC.Common.Followup.cellMeasure_eq_strict θ s

/-- Measurability needed to interpret the actual binds, not a normalization or
limit assumption. The exact countable-cell Giry/Fubini implementation remains
project proof work; BC (18),(22),(30), Fig.24 fixes the mathematical kernel. -/
theorem ordinary_kernel_measurability :
    Measurable criticalTreeMeasure ∧ Measurable spineStepMeasure := by
  exact WP.V5.Brownian.BC.Common.Followup.ordinary_kernel_measurability

/-- Independent classical BC Theorem 9/Fig.24, with the standard countable-time
Markov extension. BC uses P_0^infinity explicitly in §5.1.2, so θ₀=0 is retained.
Proof pending; it is not an instance supplied by defining this structure. -/
theorem classical_spine_source_exists (θ₀ : SpineType) :
    Nonempty (ClassicalSpineSource θ₀) := by
  obtain ⟨μ,hμ,hc⟩ := SourceConstruction.actual_spine_source_tuple θ₀
  exact ⟨{ probability := μ, isProbability := hμ, cylinders := hc }⟩

/-- The finite prefix laws are genuine probability laws conditionally on the
precise independent source. No finite-tree comparison was needed. -/
theorem prefixMeasure_probability (θ₀ : SpineType) (S : ClassicalSpineSource θ₀)
    (h : ℕ) : IsProbabilityMeasure (prefixMeasure h θ₀.val) := by
  rw [← S.cylinders h]
  infer_instance

end WP.V5.Brownian.BC.Common
