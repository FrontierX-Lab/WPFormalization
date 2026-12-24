import Papers.WP.Proof.RandomGeometry.V5BCNative.CutrootComparison.DegreeComparison
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootBias.Bounds
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootEnvelope.All

/-! Own transfer from moments of the literal cut-root measure to the SAME
native bounded-bias root law, including all existing physical root marks.
No classical BC identification or tail estimate is assumed as a field. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.CutRootComparison
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot RedSlots RootBias

theorem actual_raw_degree_moment_le_two_cutRoot (F : ℕ → ℝ≥0∞) :
    (∫⁻ d : RootBlobSeed, F (blackPorts d.1) ∂rootPatchMeasure) ≤
      2 * ∫⁻ d : RootBlobSeed, F (blackPorts d.1) ∂cutRootMeasure := by
  have hF : Measurable F := measurable_of_countable F
  have h := lintegral_mono' actual_native_degree_le_two_cutRoot (le_refl F)
  rw [lintegral_smul_measure] at h
  simpa only [nativeDegreeMeasure,cutRootDegreeMeasure,smul_eq_mul,
    lintegral_map hF measurable_blackPortsSeed] using h

theorem actual_raw_degree_moment_ne_top (F : ℕ → ℝ≥0∞)
    (h : (∫⁻ d : RootBlobSeed, F (blackPorts d.1) ∂cutRootMeasure) ≠ ∞) :
    (∫⁻ d : RootBlobSeed, F (blackPorts d.1) ∂rootPatchMeasure) ≠ ∞ := by
  apply ne_top_of_le_ne_top _ (actual_raw_degree_moment_le_two_cutRoot F)
  exact ENNReal.mul_ne_top (by simp) h

theorem actual_biased_root_finite_of_cutRoot (h : cutRootMeasure univ ≠ ∞) :
    biasedRootPatchMeasure univ ≠ ∞ :=
  (raw_mass_ne_top_iff).mp (actual_native_raw_finite_of_cutRoot h)

theorem actual_native_rootPatchQ_probability (h : cutRootMeasure univ ≠ ∞) :
    IsProbabilityMeasure rootPatchQ :=
  rootPatchQ_probability NativeQ.raw_biased_mass_ne_zero (actual_biased_root_finite_of_cutRoot h)

theorem actual_native_rootDecorationQ_probability (h : cutRootMeasure univ ≠ ∞) :
    IsProbabilityMeasure rootDecorationQ :=
  rootDecorationQ_probability NativeQ.raw_biased_mass_ne_zero (actual_biased_root_finite_of_cutRoot h)

theorem actual_rootPatchQ_degree_moment_ne_top (F : ℕ → ℝ≥0∞)
    (h : (∫⁻ d : RootBlobSeed, F (blackPorts d.1) ∂cutRootMeasure) ≠ ∞) :
    (∫⁻ d : RootBlobSeed, F (blackPorts d.1) ∂rootPatchQ) ≠ ∞ := by
  rw [rootPatchQ,lintegral_smul_measure]
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr NativeQ.raw_biased_mass_ne_zero
  · apply ne_top_of_le_ne_top (actual_raw_degree_moment_ne_top F h)
    exact lintegral_mono' biased_le_raw le_rfl

theorem actual_mark_degree_integral (F : ℕ → ℝ≥0∞) :
    (∫⁻ d : RootDecoration, F (blackPorts d.1) ∂rootDecorationQ) =
      ∫⁻ d : RootBlobSeed, F (blackPorts d.1) ∂rootPatchQ := by
  have hF : Measurable (fun d : RootBlobSeed => F (blackPorts d.1)) :=
    (measurable_of_countable F).comp measurable_blackPortsSeed
  have h := lintegral_map hF measurable_forgetRootMark (μ := rootDecorationQ)
  rw [rootDecorationQ_forget] at h
  exact h.symm

theorem actual_marked_degree_moment_ne_top (F : ℕ → ℝ≥0∞)
    (h : (∫⁻ d : RootBlobSeed, F (blackPorts d.1) ∂cutRootMeasure) ≠ ∞) :
    (∫⁻ d : RootDecoration, F (blackPorts d.1) ∂rootDecorationQ) ≠ ∞ := by
  rw [actual_mark_degree_integral F]
  exact actual_rootPatchQ_degree_moment_ne_top F h

theorem actual_rootFiveHalves_ne_top_of_cutRoot
    (h : (∫⁻ d : RootBlobSeed, ENNReal.ofReal ((blackPorts d.1 : ℝ)^((5:ℝ)/2)) ∂cutRootMeasure) ≠ ∞) :
    RootEnvelope.rootFiveHalvesMoment ≠ ∞ :=
  actual_marked_degree_moment_ne_top (fun K => ENNReal.ofReal ((K : ℝ)^((5:ℝ)/2))) h

theorem actual_expectedChildren_ne_top_of_cutRoot
    (h : (∫⁻ d : RootBlobSeed, ENNReal.ofReal ((blackPorts d.1 : ℝ)^((5:ℝ)/2)) ∂cutRootMeasure) ≠ ∞) :
    expectedChildren ≠ ∞ :=
  RootEnvelope.expectedChildren_ne_top_of_fivehalves (actual_rootFiveHalves_ne_top_of_cutRoot h)

end WP.V5.Brownian.BC.CutRootComparison
