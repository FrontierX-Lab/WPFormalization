import Papers.WP.Proof.Geometry.ProjectiveConfigurationTopology
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Actual analytic atlas on the natural complex configuration orbit quotient.
The single chart is the already identified normalization map into the open
affine configuration locus. Its underlying topology is not changed. -/

noncomputable section
namespace WP.Geometry.ProjectiveConfiguration

open Matrix OnePoint Set Topology
open scoped Manifold ContDiff

/-- An explicit nonempty configuration for every number of remaining labels. -/
def complexStandardParameter (n : ℕ) : Parameter ℂ n where
  toFun i := ⟨((i.val + 2 : ℕ) : ℂ), by
    constructor
    · exact_mod_cast (by omega : i.val + 2 ≠ 0)
    · exact_mod_cast (by omega : i.val + 2 ≠ 1)⟩
  inj' := by
    intro i j h
    have h' := congrArg Subtype.val h
    change ((i.val + 2 : ℕ) : ℂ) = ((j.val + 2 : ℕ) : ℂ) at h'
    have he : i.val + 2 = j.val + 2 := by exact_mod_cast h'
    apply Fin.ext
    omega

instance complexOrbitNonempty (n : ℕ) : Nonempty (OrbitQuotient ℂ n) :=
  ⟨projection (canonical (complexStandardParameter n))⟩

/-- The genuine normalized coordinates, in the ordinary complex vector space. -/
def complexCoordinates (n : ℕ) (q : OrbitQuotient ℂ n) : Fin n → ℂ :=
  (complexQuotientHomeomorphAffineLocus n q).val

@[simp] theorem complexCoordinates_apply (n : ℕ) (q : OrbitQuotient ℂ n) (i : Fin n) :
    complexCoordinates n q i = (quotientCoordinates q i).val := rfl

@[simp] theorem complexCoordinates_projection_canonical (n : ℕ) (z : Parameter ℂ n) :
    complexCoordinates n (projection (canonical z)) = parameterTuple z := by
  ext i
  simp [parameterTuple]

theorem range_complexCoordinates (n : ℕ) : range (complexCoordinates n) = affineLocus ℂ n := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact (complexQuotientHomeomorphAffineLocus n q).property
  · intro hz
    refine ⟨(complexQuotientHomeomorphAffineLocus n).symm ⟨z, hz⟩, ?_⟩
    exact congrArg Subtype.val ((complexQuotientHomeomorphAffineLocus n).apply_symm_apply ⟨z, hz⟩)

theorem complexCoordinates_isOpenEmbedding (n : ℕ) : IsOpenEmbedding (complexCoordinates n) :=
  (isOpen_affineLocus (K := ℂ) n).isOpenEmbedding_subtypeVal.comp
    (complexQuotientHomeomorphAffineLocus n).isOpenEmbedding

instance complexOrbitT2 (n : ℕ) : T2Space (OrbitQuotient ℂ n) :=
  (complexCoordinates_isOpenEmbedding n).isEmbedding.t2Space

instance complexOrbitSecondCountable (n : ℕ) : SecondCountableTopology (OrbitQuotient ℂ n) :=
  (complexCoordinates_isOpenEmbedding n).isEmbedding.secondCountableTopology

instance complexOrbitLocallyCompact (n : ℕ) : LocallyCompactSpace (OrbitQuotient ℂ n) :=
  (complexCoordinates_isOpenEmbedding n).locallyCompactSpace

/-- A single actual coordinate chart, with source the whole original quotient. -/
def complexGlobalChart (n : ℕ) :
    OpenPartialHomeomorph (OrbitQuotient ℂ n) (Fin n → ℂ) :=
  (complexCoordinates_isOpenEmbedding n).toOpenPartialHomeomorph (complexCoordinates n)

@[simp] theorem complexGlobalChart_apply (n : ℕ) (q : OrbitQuotient ℂ n) :
    complexGlobalChart n q = complexCoordinates n q := rfl

@[simp] theorem complexGlobalChart_source (n : ℕ) : (complexGlobalChart n).source = univ :=
  (complexCoordinates_isOpenEmbedding n).toOpenPartialHomeomorph_source (complexCoordinates n)

@[simp] theorem complexGlobalChart_target (n : ℕ) :
    (complexGlobalChart n).target = affineLocus ℂ n := by
  rw [complexGlobalChart, IsOpenEmbedding.toOpenPartialHomeomorph_target, range_complexCoordinates]

theorem complexGlobalChart_transition_identity (n : ℕ) (z : Fin n → ℂ)
    (hz : z ∈ affineLocus ℂ n) :
    complexGlobalChart n ((complexGlobalChart n).symm z) = z :=
  (complexGlobalChart n).right_inv (by simpa only [complexGlobalChart_target] using hz)

theorem complexGlobalChart_symm_parameter (n : ℕ) (z : Parameter ℂ n) :
    (complexGlobalChart n).symm (parameterTuple z) = projection (canonical z) := by
  rw [← complexCoordinates_projection_canonical n z]
  exact (complexGlobalChart n).left_inv (by simp)

instance complexQuotientChartedSpace (n : ℕ) :
    ChartedSpace (Fin n → ℂ) (OrbitQuotient ℂ n) :=
  (complexCoordinates_isOpenEmbedding n).singletonChartedSpace

theorem chartAt_eq_complexGlobalChart (n : ℕ) (q : OrbitQuotient ℂ n) :
    chartAt (Fin n → ℂ) q = complexGlobalChart n := rfl

theorem atlas_eq_singleton (n : ℕ) :
    atlas (Fin n → ℂ) (OrbitQuotient ℂ n) = {complexGlobalChart n} := rfl

instance complexQuotientAnalytic (n : ℕ) :
    IsManifold 𝓘(ℂ, Fin n → ℂ) ω (OrbitQuotient ℂ n) :=
  (complexCoordinates_isOpenEmbedding n).isManifold_singleton

/-- The very same charts, with the model vector space regarded over the reals. -/
instance realQuotientAnalytic (n : ℕ) :
    IsManifold 𝓘(ℝ, Fin n → ℂ) ω (OrbitQuotient ℂ n) :=
  (complexCoordinates_isOpenEmbedding n).isManifold_singleton

theorem complexCoordinates_analytic (n : ℕ) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (complexCoordinates n) :=
  contMDiff_isOpenEmbedding (complexCoordinates_isOpenEmbedding n)

theorem realCoordinates_analytic (n : ℕ) :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ω (complexCoordinates n) :=
  contMDiff_isOpenEmbedding (complexCoordinates_isOpenEmbedding n)

theorem complexGlobalChart_symm_analyticOn (n : ℕ) :
    ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (complexGlobalChart n).symm (affineLocus ℂ n) := by
  rw [← range_complexCoordinates]
  exact contMDiffOn_isOpenEmbedding_symm (complexCoordinates_isOpenEmbedding n)

theorem realGlobalChart_symm_analyticOn (n : ℕ) :
    ContMDiffOn 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ω
      (complexGlobalChart n).symm (affineLocus ℂ n) := by
  rw [← range_complexCoordinates]
  exact contMDiffOn_isOpenEmbedding_symm (complexCoordinates_isOpenEmbedding n)

theorem complex_model_finrank (n : ℕ) : Module.finrank ℂ (Fin n → ℂ) = n :=
  Module.finrank_fin_fun ℂ

theorem real_model_finrank (n : ℕ) : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
  simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, Nat.mul_comm]

theorem complex_tangent_finrank (n : ℕ) (q : OrbitQuotient ℂ n) :
    Module.finrank ℂ (TangentSpace 𝓘(ℂ, Fin n → ℂ) q) = n :=
  complex_model_finrank n

theorem real_tangent_finrank (n : ℕ) (q : OrbitQuotient ℂ n) :
    Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin n → ℂ) q) = 2 * n :=
  real_model_finrank n

/-- Borel measurable structure from the already fixed natural quotient topology. -/
instance complexOrbitMeasurableSpace (n : ℕ) : MeasurableSpace (OrbitQuotient ℂ n) :=
  borel (OrbitQuotient ℂ n)

instance complexOrbitBorelSpace (n : ℕ) : BorelSpace (OrbitQuotient ℂ n) := ⟨rfl⟩

theorem complexCoordinates_measurable (n : ℕ) : Measurable (complexCoordinates n) :=
  (complexCoordinates_isOpenEmbedding n).continuous.measurable

def complexQuotientMeasurableEquivAffineLocus (n : ℕ) :
    OrbitQuotient ℂ n ≃ᵐ affineLocus ℂ n :=
  (complexQuotientHomeomorphAffineLocus n).toMeasurableEquiv


end WP.Geometry.ProjectiveConfiguration
