import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ZeroMeanAtlasTail
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ZeroMeanAtlasSubspace
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.FormEnergyRestriction
import Papers.WP.Proof.Spectral.ActualFormAlgebra.Triangle

/-! The original zero-mean cusp condition makes closed energy balls
precompact in the literal physical quotient L². -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Filter Set MeasureTheory Metric
open scoped MatrixGroups UpperHalfPlane ContDiff ENNReal Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.DenseSpectral.ActualDualEnergy WP.V5.Spectral.ActualFormAlgebra
open WP.V5.Stage1.DenseCuspZero WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.Spectral.RelativeGeodesic

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)

private theorem original_restriction_norm_sq_add_compl (K : Set (ActualPDE.Surface Γ))
    (hK : MeasurableSet K) (x : ActualOperator.H Γ) :
    ‖quotientL2Restrict Γ K x‖^2 + ‖quotientL2Restrict Γ Kᶜ x‖^2 = ‖x‖^2 := by
  rw [quotientL2Restrict_norm_sq,quotientL2Restrict_norm_sq]
  have hI := (memLp_two_iff_integrable_sq_norm (Lp.memLp x).aestronglyMeasurable).mp (Lp.memLp x)
  rw [integral_add_compl hK hI]
  have he := complexLp_norm_sq_eq_integral (Lp.memLp x)
  simpa only [Lp.toLp_coeFn] using he.symm

private theorem original_restriction_norm_sq_eq_squareMass (K : Set (ActualPDE.Surface Γ))
    (x : ActualOperator.H Γ) :
    ENNReal.ofReal (‖quotientL2Restrict Γ K x‖^2) = squareMass x K := by
  have h := quotientL2Restrict_toLp Γ K (Lp.memLp x)
  rw [Lp.toLp_coeFn] at h
  rw [h,←l2_square_mass_eq _ ((Lp.memLp x).mono_measure Measure.restrict_le_self)]
  rfl

/-- The original subspace with zero cusp means above the common height
has precompact unit mass and energy balls in actual L². -/
theorem totallyBounded_original_zero_mean_energy_ball
    (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    (a : ℝ) (hDeep : 1/(2*Real.sinh (1/4)) < a) :
    TotallyBounded {u : ActualOperator.H Γ |
      u ∈ originalZeroMeanAtlasSubspace Γ C hArea a hDeep ∧
      ‖u‖≤1 ∧ energy Γ hG u≤1} := by
  classical
  let Z := originalZeroMeanAtlasSubspace Γ C hArea a hDeep
  let S := {u : ActualOperator.H Γ | u∈Z ∧ ‖u‖≤1 ∧ energy Γ hG u≤1}
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨H,hH⟩ := (finite_range C.height).bddAbove
  let Y := max (max a H+1) (4/ε)
  have hMax : max a H < Y := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_left _ _)
  have hYa : a<Y := (le_max_left a H).trans_lt hMax
  have hY0 : 0<Y := (by positivity : 0<4/ε).trans_le (le_max_right _ _)
  have hHeight (j : Fin C.count) : C.height j<Y :=
    ((hH (mem_range_self j)).trans (le_max_right _ _)).trans_lt hMax
  have hSmall : Y⁻¹ ≤ ε/4 := by
    apply (inv_le_iff_one_le_mul₀ hY0).mpr
    have hh := (div_le_iff₀ hε).mp (show 4/ε ≤ Y from le_max_right _ _)
    nlinarith
  obtain ⟨K,hK,hKT⟩ := exists_compact_original_atlas_trim Γ C Y
  let R := quotientL2Restrict Γ K
  have hR : TotallyBounded (R '' S) :=
    (totallyBounded_quotient_restricted_actual_energy Γ hG K hK 1 zero_le_one).subset <| by
      rintro _ ⟨u,hu,rfl⟩
      refine ⟨u,⟨hu.2.1,?_⟩,rfl⟩
      simpa using hu.2.2
  obtain ⟨t,ht,hf,hc⟩ := Metric.finite_approx_of_totallyBounded hR (ε/2) (by positivity)
  have hLift (x : t) : ∃ u, u∈S ∧ R u=x.val := ht x.property
  choose c hcS hcR using hLift
  let : Finite t := hf
  refine ⟨range c,finite_range c,?_⟩
  intro u hu
  obtain ⟨y,hy,huy⟩ := mem_iUnion₂.mp (hc ⟨u,hu,rfl⟩)
  let v := c ⟨y,hy⟩
  have hv : v∈S := hcS ⟨y,hy⟩
  have hDist : ‖R (u-v)‖ < ε/2 := by
    rw [Metric.mem_ball,dist_eq_norm] at huy
    rw [map_sub,hcR ⟨y,hy⟩]
    exact huy
  have hEn : energy Γ hG (u-v) ≤ 4 := by
    have h := actual_energy_add_le Γ hG u (-v)
    rw [actual_energy_neg,←sub_eq_add_neg] at h
    calc
      _ ≤ 2*energy Γ hG u+2*energy Γ hG v := h
      _ ≤ 2*1+2*1 := by
        gcongr
        · exact hu.2.2
        · exact hv.2.2
      _ = _ := by norm_num
  let d := u-v
  have hD : d∈Z := Z.sub_mem hu.1 hv.1
  have hMean : HasZeroTailMeans C a⁻¹ d := by
    apply (mem_original_zero_mean_atlas_subspace_iff Γ C hArea a⁻¹ (by simpa only [inv_inv] using hDeep) _ (Lp.memLp d)).mp
    simpa only [inv_inv,Lp.toLp_coeFn] using hD
  have hMeas : (volume : Measure ℝ).restrict (Ici (Y⁻¹)⁻¹) ≤ volume.restrict (Ici (a⁻¹)⁻¹) := by
    simp only [inv_inv]
    exact Measure.restrict_mono (Ici_subset_Ici.mpr hYa.le) le_rfl
  have hMeanY : HasZeroTailMeans C Y⁻¹ d := fun j => (hMean j).filter_mono (ae_mono hMeas)
  have he : weakEnergy Γ d = energy Γ hG d := by
    simpa only [Lp.toLp_coeFn] using (ApprovedClassical.actual_form_dictionary Γ hG d (Lp.memLp d)).symm
  have hTail := original_atlas_zero_mean_tail_mass_le Γ C Y⁻¹ (inv_pos.mpr hY0)
    (by simpa only [inv_inv] using hDeep.trans hYa) (by simpa only [inv_inv] using hHeight)
    hG (Lp.memLp d) (he.symm ▸ hEn.trans_lt (by norm_num)) hMeanY
  have hComp : ‖quotientL2Restrict Γ Kᶜ d‖^2 ≤ (ε/2)^2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
    rw [original_restriction_norm_sq_eq_squareMass]
    calc
      _ ≤ squareMass d (originalAtlasDeepTails Γ C Y) :=
        lintegral_mono' (Measure.restrict_mono hKT le_rfl) le_rfl
      _ ≤ ENNReal.ofReal ((Y⁻¹)^2/(4*Real.pi^2))*weakEnergy Γ d := by
        simpa only [inv_inv] using hTail
      _ ≤ ENNReal.ofReal ((Y⁻¹)^2/(4*Real.pi^2))*4 := by rw [he]; gcongr
      _ ≤ ENNReal.ofReal ((ε/2)^2) := by
        rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by positivity : 0 ≤ (Y⁻¹)^2/(4*Real.pi^2))]
        apply ENNReal.ofReal_le_ofReal
        have hp : 1≤Real.pi^2 := by nlinarith [Real.pi_gt_three]
        have hq := pow_le_pow_left₀ (inv_nonneg.mpr hY0.le) hSmall 2
        calc
          _ = (Y⁻¹)^2/(Real.pi^2) := by field_simp [Real.pi_ne_zero]
          _ ≤ (Y⁻¹)^2 := (div_le_iff₀ (by positivity)).mpr (le_mul_of_one_le_right (by positivity) hp)
          _ ≤ (ε/2)^2 := by nlinarith
  have hSq := original_restriction_norm_sq_add_compl Γ K hK.isClosed.measurableSet d
  have hNorm : ‖d‖ < ε := by
    have hLocal := pow_lt_pow_left₀ hDist (norm_nonneg (R d)) (by norm_num : (2:ℕ)≠0)
    apply (sq_lt_sq₀ (norm_nonneg d) hε.le).mp
    nlinarith
  exact mem_iUnion₂.mpr ⟨v,⟨⟨y,hy⟩,rfl⟩,by simpa [Metric.mem_ball,dist_eq_norm,d] using hNorm⟩

#print axioms totallyBounded_original_zero_mean_energy_ball

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
