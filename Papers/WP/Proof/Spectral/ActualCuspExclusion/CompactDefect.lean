import Papers.WP.Proof.Spectral.ActualCuspExclusion.QuarterCore
import Papers.WP.Proof.Spectral.ActualCuspExclusion.Hardy
import Papers.WP.Proof.Geometry.CanonicalUnitCuspTrimming
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreRepresentatives
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CoreEnergyPairing
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CompactRestriction

/-! A sharp energy lower bound on the actual closed graph, with a defect
measured on a fixed compact subset of the same quotient. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Stage1.CriticalTrials

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem continuous_of_actual_smooth (u : ActualPDE.Surface Γ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) : Continuous u := by
  apply (OrbitSurface.continuous_iff Γ u).mpr
  have h := hu.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
    (fun z : ℍ => z.im_pos)
  apply h.congr
  intro z
  exact dite_eq_left z.im_pos

private theorem norm_sq_toLp_eq_integral_raw (u : ActualPDE.Surface Γ → ℂ)
    (hu : MemLp u 2 (ActualPDE.surfaceArea Γ)) :
    ‖hu.toLp u‖ ^ 2 = ∫ q, ‖u q‖ ^ 2 ∂ActualPDE.surfaceArea Γ := by
  rw [complexLp_norm_sq_eq_integral]

private theorem norm_sq_restrict_toLp_eq_integral_raw (K : Set (ActualPDE.Surface Γ))
    (u : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (ActualPDE.surfaceArea Γ)) :
    ‖quotientL2Restrict Γ K (hu.toLp u)‖ ^ 2 =
      ∫ q in K, ‖u q‖ ^ 2 ∂ActualPDE.surfaceArea Γ := by
  rw [quotientL2Restrict_norm_sq]
  apply integral_congr_ae
  exact (ae_restrict_of_ae (MemLp.coeFn_toLp hu)).mono
    fun q h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h

variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- The sharp quarter-energy estimate on the original graph holds up to the
actual L² mass on one fixed compact subset. -/
theorem exists_actual_quotient_quarter_compact_defect :
    ∃ K : Set (ActualPDE.Surface Γ), IsCompact K ∧
      ∀ p ∈ closedDifferentialGraph Γ,
        (1 / 4 : ℝ) * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re +
          (5 / 4 : ℝ) * ‖quotientL2Restrict Γ K p.1‖ ^ 2 := by
  classical
  have hFin := (measure_lt_top (ActualPDE.surfaceArea Γ) univ).ne
  let : Finite (ParabolicCuspClass Γ) := finite_parabolicCuspClass Γ hFin
  let : Fintype (ParabolicCuspClass Γ) := Fintype.ofFinite _
  obtain ⟨g, P, hClass, hFrame, _, hDisjoint, hOpen⟩ := actual_complete_unit_cusp_charts Γ
  let X := ParabolicCuspClass Γ
  let B (c : X) := actualUnitCuspHeightRegion Γ (P c) (Ioi (1 : ℝ))
  let T (c : X) := actualUnitCuspHeightRegion Γ (P c) (Ioi (2 : ℝ))
  let D (c : X) := actualUnitCuspHeightRegion Γ (P c) (Ioc (1 : ℝ) 2)
  let K := (⋃ c, T c)ᶜ
  have hB (c : X) : MeasurableSet (B c) := by
    change MeasurableSet (actualUnitCuspHeightRegion Γ (P c) (Ioi 1))
    rw [actualUnitCuspHeightRegion_Ioi Γ (P c) 1 zero_lt_one]
    exact (hOpen c).measurableSet
  have hBD : Pairwise (Disjoint on B) := by
    intro c d hcd
    change Disjoint (actualUnitCuspHeightRegion Γ (P c) (Ioi 1))
      (actualUnitCuspHeightRegion Γ (P d) (Ioi 1))
    rw [actualUnitCuspHeightRegion_Ioi Γ (P c) 1 zero_lt_one,
      actualUnitCuspHeightRegion_Ioi Γ (P d) 1 zero_lt_one]
    exact hDisjoint hcd
  have hTB (c : X) : T c ⊆ B c :=
    image_mono (prod_mono_right fun (y : ℝ) (hy : y ∈ Ioi (2 : ℝ)) =>
      show y ∈ Ioi (1 : ℝ) from (show (1 : ℝ) < 2 by norm_num).trans hy)
  have hDB (c : X) : D c ⊆ B c :=
    image_mono (prod_mono_right Ioc_subset_Ioi_self)
  have hTD : Pairwise (Disjoint on T) := fun c d hcd =>
    (hBD hcd).mono (hTB c) (hTB d)
  have hDD : Pairwise (Disjoint on D) := fun c d hcd =>
    (hBD hcd).mono (hDB c) (hDB d)
  have hT (c : X) : MeasurableSet (T c) := by
    change MeasurableSet (actualUnitCuspHeightRegion Γ (P c) (Ioi 2))
    rw [actualUnitCuspHeightRegion_eq_cuspClassRegionAt Γ (P c) (g c) (hFrame c) 2 (by norm_num),
      hClass c]
    exact (isOpen_cuspClassRegionAt Γ _ c).measurableSet
  have hInj (c : X) := injOn_actualUnitCuspHeightProjection Γ (P c) (g c).val
    (g c).property (hFrame c)
  have hD (c : X) : MeasurableSet (D c) :=
    (measurableSet_Ico.prod measurableSet_Ioc).image_of_measurable_injOn
      (measurable_actualUnitCuspHeightProjection Γ (P c))
      ((hInj c).mono (prod_mono_right Ioc_subset_Ioi_self))
  have hDK (c : X) : D c ⊆ K := by
    intro z hz hzT
    obtain ⟨d, hzd⟩ := mem_iUnion.mp hzT
    by_cases hcd : c = d
    · subst d
      obtain ⟨p, hp, hpz⟩ := hz
      obtain ⟨q, hq, hqz⟩ := hzd
      have hp' : p ∈ Ico (0 : ℝ) 1 ×ˢ Ioi (1 : ℝ) :=
        ⟨hp.1, hp.2.1⟩
      have hq' : q ∈ Ico (0 : ℝ) 1 ×ˢ Ioi (1 : ℝ) :=
        ⟨hq.1, (show (1 : ℝ) < 2 by norm_num).trans hq.2⟩
      have he := hInj c hp' hq' (hpz.trans hqz.symm)
      rw [he] at hp
      exact (not_lt_of_ge hp.2.2) hq.2
    · exact disjoint_left.mp (hBD hcd) (hDB c hz) (hTB d hzd)
  have hK : IsCompact K := isCompact_compl_actualUnitCuspHeightTwoRegions Γ hFin g P hClass hFrame
  refine ⟨K, hK, ?_⟩
  let C : Set (H Γ × H Γ) := {p |
    (1 / 4 : ℝ) * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re +
      (5 / 4 : ℝ) * ‖quotientL2Restrict Γ K p.1‖ ^ 2}
  have hCC : IsClosed C := by
    apply isClosed_le
    · fun_prop
    · exact ((Complex.continuous_re.comp (continuous_fst.inner continuous_snd)).add
        (((quotientL2Restrict Γ K).continuous.comp continuous_fst).norm.pow 2 |>.const_mul (5/4)))
  have hCore : (compactCoreGraph Γ : Set (H Γ × H Γ)) ⊆ C := by
    intro p hp
    obtain ⟨u, v, hu, hv, huC, hUV, hup, hvp⟩ := (compactCoreGraph_mem_iff Γ p).mp hp
    obtain ⟨e, heC, heK, he₀, he, hePair⟩ := exists_compactCore_energy_density_eq_inner Γ p
      hu hv huC hUV hup hvp
    let μ := ActualPDE.surfaceArea Γ
    let m (q : ActualPDE.Surface Γ) := ‖u q‖ ^ 2
    have hm₀ (q : ActualPDE.Surface Γ) : 0 ≤ m q := sq_nonneg _
    have hm : Integrable m μ := (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
    have heI : Integrable e μ := heC.integrable_of_hasCompactSupport heK
    have hmK : ∫ q, m q ∂μ = (∫ q in K, m q ∂μ) + ∫ q in ⋃ c, T c, m q ∂μ := by
      have hMu : K ∪ (⋃ c, T c) = univ := compl_union_self _
      have hBd : Disjoint K (⋃ c, T c) := disjoint_compl_left
      rw [← setIntegral_univ, ← hMu, setIntegral_union hBd (MeasurableSet.iUnion hT)
        (hm.mono_measure Measure.restrict_le_self) (hm.mono_measure Measure.restrict_le_self)]
    have hSum : (∫ q in ⋃ c, T c, m q ∂μ) ≤
        4 * (∫ q, e q ∂μ) + 4 * (∫ q in K, m q ∂μ) := by
      rw [integral_iUnion_fintype hT hTD (fun _ => hm.mono_measure Measure.restrict_le_self)]
      calc
        _ ≤ ∑ c, (4 * (∫ q in B c, e q ∂μ) + 4 * (∫ q in D c, m q ∂μ)) :=
          Finset.sum_le_sum fun c _ => actualUnitCuspHeight_hardy Γ (P c) (g c).val
            (g c).property (hFrame c) u hu (continuous_of_actual_smooth Γ u hu).measurable
            e heC.measurable heI he₀ he
        _ = 4 * (∫ q in ⋃ c, B c, e q ∂μ) + 4 * (∫ q in ⋃ c, D c, m q ∂μ) := by
          rw [integral_iUnion_fintype hB hBD (fun _ => heI.mono_measure Measure.restrict_le_self),
            integral_iUnion_fintype hD hDD (fun _ => hm.mono_measure Measure.restrict_le_self),
            Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left
            (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall he₀) heI)
            (by norm_num))
          (mul_le_mul_of_nonneg_left
            (integral_mono_measure
              (Measure.restrict_mono (iUnion_subset hDK) le_rfl)
              (Eventually.of_forall hm₀) (hm.mono_measure Measure.restrict_le_self)) (by norm_num))
    have hMass := norm_sq_toLp_eq_integral_raw Γ u hu.2
    have hMassK := norm_sq_restrict_toLp_eq_integral_raw Γ K u hu.2
    change (1 / 4 : ℝ) * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re +
      (5 / 4 : ℝ) * ‖quotientL2Restrict Γ K p.1‖ ^ 2
    rw [← hePair, ← hup, hMass, hMassK]
    linarith only [hmK, hSum]
  exact closure_minimal hCore hCC

end WP.V5.Task2.CriticalMoving.ActualOperator
