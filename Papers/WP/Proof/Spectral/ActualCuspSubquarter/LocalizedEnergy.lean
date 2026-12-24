import Papers.WP.Proof.Spectral.ActualCuspSubquarter.CollarDeficit
import Papers.WP.Proof.Spectral.ActualCuspSubquarter.FixedCollarCore
import Papers.WP.Proof.Spectral.ActualCuspSubquarter.CutoffProduct

/-! A single compact cutoff controls the actual Rayleigh-negative space after
imposing finitely many original cusp mean conditions. -/

noncomputable section
set_option autoImplicit false

open Filter Function MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ContDiff ENNReal BigOperators

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 1700000 in
-- The only finite partition is by the genuine cofinite cusp classes.
/-- On functions with Rayleigh quotient below one quarter and vanishing unit
cusp means, a single compact cutoff is nonzero and has energy bounded by
a fixed multiple of its own square mass. -/
theorem exists_actual_subquarter_localizer
    (hFin : OrbitSurface.area Γ univ ≠ ⊤)
    (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
    (P : ParabolicCuspClass Γ → SL(2, ℝ))
    (hg : ∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c)
    (hF : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨ inFrame (P c) (g c).val = -unipotent 1) :
    ∃ (K : Set (ActualPDE.Surface Γ)) (χ : ActualPDE.Surface Γ → ℂ) (B : ℝ),
      IsCompact K ∧ 0 ≤ B ∧
      ∀ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
        (hC1 : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet),
        let e := complexSurfaceGradientDensity Γ u hC1
        Integrable e (ActualPDE.surfaceArea Γ) →
        (∫ q, e q ∂ActualPDE.surfaceArea Γ) < (1 / 4) * ‖hu.2.toLp u‖ ^ 2 →
        (∀ c, actualUnitCuspMean Γ (P c) u = 0) →
        let v (q : ActualPDE.Surface Γ) := χ q * u q
        ∃ hv : ActualPDE.IsSmoothSquareIntegrable Γ v, tsupport v ⊆ K ∧ 0 < ‖hv.2.toLp v‖ ^ 2 ∧
          let hv₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ v)
              UpperHalfPlane.upperHalfPlaneSet := hv.1.of_le (by simp)
          Integrable (complexSurfaceGradientDensity Γ v hv₁) (ActualPDE.surfaceArea Γ) ∧
          (∫ q, complexSurfaceGradientDensity Γ v hv₁ q ∂ActualPDE.surfaceArea Γ) ≤
            B * ‖hv.2.toLp v‖ ^ 2 := by
  classical
  let := finite_parabolicCuspClass Γ hFin
  let := Fintype.ofFinite (ParabolicCuspClass Γ)
  let T (c : ParabolicCuspClass Γ) := actualUnitCuspHeightRegion Γ (P c) (Ioi (1 : ℝ))
  let C (c : ParabolicCuspClass Γ) := actualUnitCuspHeightRegion Γ (P c) (Ioc (1 : ℝ) 2)
  let K₁ := (⋃ c, T c)ᶜ
  let K₂ := (⋃ c, actualUnitCuspHeightRegion Γ (P c) (Ioi (2 : ℝ)))ᶜ
  obtain ⟨hK₁, hK₂, hCover, χ, hχ, h01, hOne, hSupp, hSmooth⟩ :=
    exists_unit_cusp_subquarter_plateau Γ hFin g P hg hF
  let χℂ (q : ActualPDE.Surface Γ) : ℂ := χ q
  have hSupp' : tsupport χℂ ⊆ K₂ := (tsupport_comp_subset Complex.ofReal_zero χ).trans hSupp
  have hχNorm (q : ActualPDE.Surface Γ) : ‖χℂ q‖ ≤ 1 := by
    simpa only [χℂ, Complex.norm_real, Real.norm_of_nonneg (h01 q).1] using (h01 q).2
  obtain ⟨B, hB, hCut⟩ := actual_compact_cutoff_product_energy Γ K₂ hK₂ χℂ
    (Complex.continuous_ofReal.comp hχ) hSmooth hSupp' hχNorm
  refine ⟨K₂, χℂ, 2 + 3 * B, hK₂, by positivity, ?_⟩
  intro u hu hC1 e hEI hLow hSeam v
  obtain ⟨hv, hvs, hVI, hVE⟩ := hCut u hu hC1 hEI
  let μ := ActualPDE.surfaceArea Γ
  let m (q : ActualPDE.Surface Γ) := ‖u q‖ ^ 2
  have hmI : Integrable m μ :=
    (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
  have hm₀ (q : ActualPDE.Surface Γ) : 0 ≤ m q := sq_nonneg _
  have he₀ (q : ActualPDE.Surface Γ) : 0 ≤ e q := by
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
    change 0 ≤ complexSurfaceGradientDensity Γ u hC1 (OrbitSurface.projection Γ z)
    rw [complexSurfaceGradientDensity_projection]
    positivity
  have hTdisj : Pairwise (Disjoint on T) := actual_height_one_tails_pairwiseDisjoint Γ g P hg hF
  have hTM (c : ParabolicCuspClass Γ) (a : ℝ) (ha : 0 < a) :
      MeasurableSet (actualUnitCuspHeightRegion Γ (P c) (Ioi a)) := by
    rw [actualUnitCuspHeightRegion_eq_cuspClassRegionAt Γ (P c) (g c) (hF c) a ha]
    exact (isOpen_cuspClassRegionAt Γ _ _).measurableSet
  have hCT (c : ParabolicCuspClass Γ) : C c ⊆ T c :=
    image_mono (prod_mono_right Ioc_subset_Ioi_self)
  have hCdisj : Pairwise (Disjoint on C) :=
    fun c d hne => (hTdisj hne).mono (hCT c) (hCT d)
  have hCM (c : ParabolicCuspClass Γ) : MeasurableSet (C c) := by
    unfold C
    rw [← actual_unit_cusp_collar_difference Γ (P c) (g c).val (g c).property (hF c)]
    exact (hTM c 1 zero_lt_one).diff (hTM c 2 (by norm_num))
  have hSplit {f : ActualPDE.Surface Γ → ℝ} (hf : Integrable f μ) :
      (∫ q, f q ∂μ) = (∫ q in K₁, f q ∂μ) + ∑ c, ∫ q in T c, f q ∂μ := by
    have hU : MeasurableSet (⋃ c, T c) := MeasurableSet.iUnion (fun c => hTM c 1 zero_lt_one)
    rw [← integral_add_compl hU hf, add_comm, integral_iUnion_fintype
      (fun c => hTM c 1 zero_lt_one) hTdisj (fun _ => hf.integrableOn)]
  have hCollar {f : ActualPDE.Surface Γ → ℝ} (hf : Integrable f μ)
      (hF₀ : ∀ q, 0 ≤ f q) :
      (∫ q in K₂, f q ∂μ) ≤ (∫ q in K₁, f q ∂μ) + ∑ c, ∫ q in C c, f q ∂μ := by
    have hCU : MeasurableSet (⋃ c, C c) := MeasurableSet.iUnion hCM
    have hDisj : Disjoint K₁ (⋃ c, C c) := by
      refine Set.disjoint_left.mpr ?_
      intro x hx hxC
      obtain ⟨c, hc⟩ := mem_iUnion.mp hxC
      exact hx (mem_iUnion.mpr ⟨c, hCT c hc⟩)
    have h := setIntegral_mono_set (hf.integrableOn (s := K₁ ∪ ⋃ c, C c))
      (Eventually.of_forall hF₀) hCover.eventuallySubset
    rw [setIntegral_union hDisj hCU hf.integrableOn hf.integrableOn,
      integral_iUnion_fintype hCM hCdisj (fun _ => hf.integrableOn)] at h
    exact h
  let D (c : ParabolicCuspClass Γ) := (∫ q in T c, e q ∂μ) -
    (1 / 4) * ∫ q in T c, m q ∂μ
  have hDef (c : ParabolicCuspClass Γ) :
      0 ≤ D c ∧ (∫ q in C c, m q ∂μ) ≤ 2 * D c ∧ (∫ q in C c, e q ∂μ) ≤ 3 * D c :=
    actualUnitCuspHeight_tail_deficit_controls_collar Γ (P c) (g c).val (g c).property
      (hF c) u hu hC1 hEI (hSeam c)
  let S := ∑ c, D c
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun c _ => (hDef c).1
  let M := ∫ q in K₁, m q ∂μ
  let E := ∫ q in K₁, e q ∂μ
  have hE₀ : 0 ≤ E := integral_nonneg he₀
  have hNeg : E + S < (1 / 4) * M := by
    have h := hLow
    rw [complexLp_norm_sq_eq_integral hu.2] at h
    change (∫ q, e q ∂μ) < (1 / 4) * ∫ q, m q ∂μ at h
    rw [hSplit hEI, hSplit hmI] at h
    have hD : S = (∑ c, ∫ q in T c, e q ∂μ) -
        (1 / 4) * ∑ c, ∫ q in T c, m q ∂μ := by
      unfold S D
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hD]
    dsimp [E, M]
    linarith
  have hMPos : 0 < M := by linarith
  have hMass2 : (∫ q in K₂, m q ∂μ) ≤ M + 2 * S := by
    refine (hCollar hmI hm₀).trans (add_le_add_right ?_ _)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun c _ => (hDef c).2.1)
  have hEnergy2 : (∫ q in K₂, e q ∂μ) ≤ E + 3 * S := by
    refine (hCollar hEI he₀).trans (add_le_add_right ?_ _)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun c _ => (hDef c).2.2)
  have hMass : M ≤ ‖hv.2.toLp v‖ ^ 2 := by
    rw [complexLp_norm_sq_eq_integral hv.2]
    have hOn : (∫ q in K₁, m q ∂μ) = ∫ q in K₁, ‖v q‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := μ) hK₁.isClosed.measurableSet] with q hq
      change ‖u q‖ ^ 2 = ‖χℂ q * u q‖ ^ 2
      have he : χℂ q = 1 := by change (χ q : ℂ) = 1; exact_mod_cast hOne q hq
      rw [he, one_mul]
    unfold M
    rw [hOn]
    exact setIntegral_le_integral
      ((memLp_two_iff_integrable_sq_norm hv.2.aestronglyMeasurable).mp hv.2)
      (Eventually.of_forall fun _ => sq_nonneg _)
  refine ⟨hv, hvs, hMPos.trans_le hMass, hVI, ?_⟩
  refine hVE.trans ?_
  change 2 * (∫ q in K₂, e q ∂μ) + 2 * B * (∫ q in K₂, m q ∂μ) ≤ _
  have hLe := add_le_add (mul_le_mul_of_nonneg_left hEnergy2 (by norm_num : 0 ≤ (2 : ℝ)))
    (mul_le_mul_of_nonneg_left hMass2 (by positivity : 0 ≤ 2 * B))
  refine hLe.trans ?_
  have hEnergy : E + 3 * S ≤ (3 / 4) * M := by linarith
  have hM2 : M + 2 * S ≤ (3 / 2) * M := by linarith
  exact (add_le_add (mul_le_mul_of_nonneg_left hEnergy (by norm_num : 0 ≤ (2 : ℝ)))
    (mul_le_mul_of_nonneg_left hM2 (by positivity : 0 ≤ 2 * B))).trans
    (by nlinarith [mul_nonneg hB (sub_nonneg.mpr hMass)])

end WP.V5.Task2.CriticalMoving.ActualOperator
