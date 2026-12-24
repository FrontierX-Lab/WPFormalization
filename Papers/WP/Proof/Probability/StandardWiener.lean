import Vendor.StandardWiener.KolmogorovExtension4.KolmogorovExtension
import Vendor.StandardWiener.BrownianMotion.Continuity.KolmogorovChentsov
import Vendor.StandardWiener.BrownianMotion.Gaussian.Moment
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Standard Wiener probability from the pinned Mathlib Brownian projective family.
The fourth moment and Kolmogorov–Chentsov modification refer to the same coordinate process.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Filter ProbabilityTheory.BrownianReal
open scoped ENNReal NNReal Topology

namespace WP.Probability.Wiener

open ProbabilityTheory

noncomputable def gaussianCoordinateMeasure : Measure (ℝ≥0 → ℝ) :=
  projectiveLimit projectiveFamily isProjectiveMeasureFamily_projectiveFamily

instance gaussianCoordinateMeasure_probability : IsProbabilityMeasure gaussianCoordinateMeasure :=
  isProbabilityMeasure_projectiveLimit isProjectiveMeasureFamily_projectiveFamily

/-- The coordinate Gaussian process, with exactly Mathlib's Brownian finite-dimensional laws. -/
theorem preBrownian_coordinate :
    IsPreBrownianReal (fun t (ω : ℝ≥0 → ℝ) => ω t) gaussianCoordinateMeasure where
  hasLaw I := ⟨I.measurable_restrict.aemeasurable,
    isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily I⟩

private theorem gaussian_fourth_moment (v : ℝ≥0) :
    ∫⁻ x : ℝ, ENNReal.ofReal |x| ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ≥0∞) ^ 2 := by
  simp_rw [← fun x : ℝ => ENNReal.ofReal_pow (n := 4) (abs_nonneg x)]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · simp_rw [show (4 : ℕ) = 2 * 2 from rfl, pow_two_mul_abs]
    rw [← centralMoment_of_integral_id_eq_zero _ (by simp), ← NNReal.sq_sqrt v,
      centralMoment_fun_two_mul_gaussianReal]
    rw [ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg _) _),
      ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      pow_mul, ← ENNReal.coe_pow, NNReal.sq_sqrt]
    norm_num [Nat.doubleFactorial, mul_comm]
  · simp_rw [← Real.norm_eq_abs]
    exact (IsGaussian.memLp_id _ _ (ENNReal.natCast_ne_top 4)).integrable_norm_pow'
  · exact ae_of_all _ fun _ => by positivity

private theorem preBrownian_kolmogorov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hBrownian : IsPreBrownianReal X P) (hMeas : ∀ t, Measurable (X t)) :
    IsAEKolmogorovProcess X P 4 2 3 := by
  apply IsKolmogorovProcess.IsAEKolmogorovProcess
  refine ⟨fun s t => ?_, fun s t => ?_, by norm_num, by norm_num⟩
  · rw [← BorelSpace.measurable_eq]
    exact (hMeas s).prodMk (hMeas t)
  · refine le_of_eq ?_
    simp only [ENNReal.rpow_ofNat, edist_dist, Real.dist_eq]
    change ∫⁻ ω, (fun x : ℝ => ENNReal.ofReal |x| ^ 4) ((X s - X t) ω) ∂P =
      3 * ENNReal.ofReal (dist s t) ^ 2
    rw [(hBrownian.hasLaw_sub s t).lintegral_comp
      (f := fun x : ℝ => ENNReal.ofReal |x| ^ 4) (by fun_prop)]
    rw [← edist_dist, edist_nndist]
    exact gaussian_fourth_moment (nndist s t)

private theorem coordinate_kolmogorov :
    IsAEKolmogorovProcess (fun t (ω : ℝ≥0 → ℝ) => ω t) gaussianCoordinateMeasure 4 2 3 :=
  preBrownian_kolmogorov preBrownian_coordinate measurable_pi_apply

/-- A continuous version of the concrete Gaussian coordinate process. -/
theorem exists_continuous_standardWiener :
    ∃ B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ,
      (∀ t, Measurable (B t)) ∧ (∀ ω, Continuous (B · ω)) ∧
      IsBrownianReal B gaussianCoordinateMeasure := by
  obtain ⟨B, hm, hmod, hholder⟩ := exists_modification_holder'
    isCoverWithBoundedCoveringNumber_Ico_nnreal coordinate_kolmogorov
    isCoverWithBoundedCoveringNumber_Ico_nnreal.c_ne_top zero_lt_one (by norm_num)
  have hcont (ω : ℝ≥0 → ℝ) : Continuous (B · ω) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨U, hU, hUholder⟩ := hholder ω t
    obtain ⟨C, hC⟩ := hUholder (1/8) (by norm_num) (by norm_num)
    exact (hC.continuousOn (by norm_num)).continuousAt hU
  exact ⟨B, hm, hcont, preBrownian_coordinate.congr (fun t => (hmod t).symm),
    Eventually.of_forall hcont⟩

noncomputable def standardWienerProcess : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ :=
  exists_continuous_standardWiener.choose

theorem standardWienerProcess_isBrownian :
    IsBrownianReal standardWienerProcess gaussianCoordinateMeasure :=
  exists_continuous_standardWiener.choose_spec.2.2

/-- The chosen version as a measurable map into continuous paths. -/
noncomputable def continuousWienerPath (ω : ℝ≥0 → ℝ) : C(ℝ≥0, ℝ) :=
  ⟨(standardWienerProcess · ω), exists_continuous_standardWiener.choose_spec.2.1 ω⟩

theorem measurable_continuousWienerPath : Measurable continuousWienerPath :=
  ContinuousMap.measurable_iff_eval.mpr exists_continuous_standardWiener.choose_spec.1

/-- Standard Wiener probability on continuous nonnegative-time real paths. -/
noncomputable def standardWienerPathLaw : ProbabilityMeasure C(ℝ≥0, ℝ) :=
  ProbabilityMeasure.map (⟨gaussianCoordinateMeasure, inferInstance⟩ :
    ProbabilityMeasure (ℝ≥0 → ℝ)) continuousWienerPath

theorem coordinate_isBrownian_standardWienerPathLaw :
    IsBrownianReal (fun t (ω : C(ℝ≥0, ℝ)) => ω t) standardWienerPathLaw.toMeasure := by
  constructor
  · constructor
    intro I
    let restriction (ω : C(ℝ≥0, ℝ)) : I → ℝ := I.restrict ω
    have hm : Measurable restriction :=
      measurable_pi_iff.mpr fun i => ContinuousMap.measurable_eval (i : ℝ≥0)
    refine ⟨hm.aemeasurable, ?_⟩
    change (gaussianCoordinateMeasure.map continuousWienerPath).map restriction = _
    rw [Measure.map_map hm measurable_continuousWienerPath]
    exact (standardWienerProcess_isBrownian.toIsPreBrownianReal.hasLaw I).map_eq
  · exact Eventually.of_forall fun ω => ω.continuous

/-- The actual continuous Wiener law has Hölder sample paths of exponent
one eighth on every fixed compact initial time interval. -/
theorem ae_holder_standardWienerPathLaw (T : ℝ≥0) :
    ∀ᵐ B : C(ℝ≥0, ℝ) ∂standardWienerPathLaw.toMeasure,
      ∃ K : ℝ≥0, HolderOnWith K (1 / 8) B (Set.Icc 0 T) := by
  obtain ⟨n, hn⟩ := exists_nat_gt T
  let cover := isCoverWithBoundedCoveringNumber_Ico_nnreal
  let U : Set ℝ≥0 := Set.Ico 0 (n + 1)
  have hU : IsOpen U := cover.isOpen n
  have hProcess := preBrownian_kolmogorov coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
    ContinuousMap.measurable_eval
  obtain ⟨Y, _, hMod, hHolder⟩ := exists_modification_holder_aux (cover.hasBoundedCoveringNumber n)
    hU hProcess (cover.c_ne_top n) zero_lt_one (by norm_num) (hβ_pos := show (0 : ℝ≥0) < 1 / 8 by norm_num)
    (by norm_num)
  have hSame : ∀ᵐ B ∂standardWienerPathLaw.toMeasure, ∀ t ∈ U, edist (Y t B) (B t) = 0 := by
    apply indistinguishable_of_edist_modification_on hU
    · exact Eventually.of_forall fun B => (hHolder B).choose_spec.continuousOn (by norm_num)
    · exact Eventually.of_forall fun B => B.continuous.continuousOn
    · intro t ht
      filter_upwards [hMod t ht] with B hB
      rw [hB, edist_self]
  filter_upwards [hSame] with B hB
  obtain ⟨K, hK⟩ := hHolder B
  refine ⟨K, (hK.congr_edist ?_).mono (show Set.Icc 0 T ⊆ U from ?_)⟩
  · intro s t hs ht
    rw [edist_eq_zero.mp (hB s hs), edist_eq_zero.mp (hB t ht)]
  · intro t ht
    exact ⟨ht.1, ht.2.trans_lt (hn.trans (lt_add_one _))⟩

end WP.Probability.Wiener
