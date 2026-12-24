import Papers.WP.Proof.Geometry.ActualComplexHalfCollarMass.ActualFullCollarEnergy
import Papers.WP.Proof.Geometry.ActualWeakOuterFourier.OriginalH1PhysicalEnergyContinuity
import Papers.WP.Proof.Geometry.ActualCylinderTraceIdentification.ActualPrimitiveWeakTraceLimit
import Papers.WP.Proof.Spectral.ActualGeneralCuspNorm.Source

/-! The local full-collar mass bound on the true weak form domain. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Task2.CriticalMoving WP.V5.DenseSpectral.ActualDualEnergy WP.V5.Spectral.GeneralCuspNorm

private theorem full_collar_radial_sqrt_memLp_top (ell R : ℝ)
    (hell : 0 < ell) (hR : 0 ≤ R) :
    MemLp (fun p : Plane => Real.sqrt (ell * Real.cosh p.1)) ∞ (modeCellMeasure (-R) R) := by
  apply memLp_top_of_bound
    ((Real.continuous_sqrt.comp
      (continuous_const.mul (Real.continuous_cosh.comp continuous_fst))).aestronglyMeasurable)
    (Real.sqrt (ell * Real.cosh R))
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
  change ‖Real.sqrt (ell * Real.cosh p.1)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr ?_) hell.le)
  rw [abs_of_nonneg hR]
  exact abs_le.mpr ⟨hp.1.1.le, hp.1.2.le⟩

private theorem full_collar_C1_mass_integral (ell R : ℝ) (hR : 0 ≤ R)
    (v : Plane → ℂ) (hv : Continuous v) :
    (∫ p, ell * Real.cosh p.1 * ‖v p‖ ^ 2 ∂modeCellMeasure (-R) R) =
      ∫ r in (-R)..R, ell * Real.cosh r *
        ∫ theta in (0 : ℝ)..1, ‖v (r, theta)‖ ^ 2 := by
  have hc : Continuous (fun p : Plane => ell * Real.cosh p.1 * ‖v p‖ ^ 2) := by fun_prop
  have hi : IntegrableOn (fun p : Plane => ell * Real.cosh p.1 * ‖v p‖ ^ 2)
      (Ioo (-R) R ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self (Subset.refl _))
  unfold modeCellMeasure
  rw [Measure.volume_eq_prod, setIntegral_prod _ hi]
  simp_rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  rw [show volume.restrict (Ioo (-R) R) = volume.restrict (Ioc (-R) R) from
    restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hR)]

private theorem full_collar_C1_mass_le_mean_energy (ell R : ℝ)
    (hell : 0 < ell) (hR : 0 ≤ R) (hsmall : ell * Real.cosh R ≤ 1)
    (v : Plane → ℂ) (hv : ContDiff ℝ 1 v) (hperiod : cylinderPeriodic v) :
    (∫ p, ell * Real.cosh p.1 * ‖v p‖ ^ 2 ∂modeCellMeasure (-R) R) ≤
      2 * ell * Real.sinh R *
        (‖∫ theta, v (R, theta) ∂circleMeasure‖ ^ 2 +
          ‖∫ theta, v (-R, theta) ∂circleMeasure‖ ^ 2) +
        8 * physicalCylinderEnergy ell (-R) R v := by
  have hm := physical_full_C1_mass_bound ell R hell hR v hv
    (fun r => by simpa only [zero_add] using hperiod r 0)
  rw [full_collar_C1_mass_integral ell R hR v hv.continuous,
    physicalCylinderEnergy_eq_coordinate_sums ell (-R) R hell v hv]
  have hmean (r : ℝ) : actualRadialCoefficient v 0 r = ∫ theta, v (r, theta) ∂circleMeasure := by
    unfold actualRadialCoefficient actualCircleCoefficient circleMeasure
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp [circleMode]
  simp only [hmean] at hm
  have hangular : 0 ≤ ∫ r in (-R)..R, (ell * Real.cosh r)⁻¹ *
      (∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (0, 1)‖ ^ 2) :=
    intervalIntegral.integral_nonneg (neg_le_self hR) fun r _ =>
      mul_nonneg (inv_nonneg.mpr (mul_pos hell (Real.cosh_pos r)).le)
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)
  have hsq : (ell * Real.cosh R) ^ 2 ≤ 1 := by
    nlinarith [(mul_pos hell (Real.cosh_pos R)).le]
  have hC : (ell * Real.cosh R) ^ 2 / (2 * Real.pi) ^ 2 ≤ 8 := by
    apply (div_le_iff₀ (sq_pos_of_pos (mul_pos (by norm_num) Real.pi_pos))).mpr
    nlinarith [Real.pi_gt_three]
  linarith [mul_le_mul_of_nonneg_right hC hangular]

/-- The physical mass on one full period of the original collar is bounded
by the actual two outer trace means and the physical weak Dirichlet energy.
Both physical Fermi weights are used, including the angular energy. -/
theorem physical_full_weak_collar_mass_le_mean_energy (ell R : ℝ)
    (hell : 0 < ell) (hR : 0 ≤ R) (hsmall : ell * Real.cosh R ≤ 1)
    (v gx gy : Plane → ℂ) (qL qR : ℝ → ℂ)
    (ht : hasCylinderH1Traces (-R) R v gx gy qL qR) :
    (∫ p, ell * Real.cosh p.1 * ‖v p‖ ^ 2 ∂modeCellMeasure (-R) R) ≤
      2 * ell * Real.sinh R *
        (‖∫ theta, qR theta ∂circleMeasure‖ ^ 2 + ‖∫ theta, qL theta ∂circleMeasure‖ ^ 2) +
        8 * ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂modeCellMeasure (-R) R := by
  obtain ⟨_,_,_,_,hv,hx,hy,hqL,hqR,s,hs,hconv,hL,hR'⟩ := ht
  let μ := modeCellMeasure (-R) R
  let rad := fun p : Plane => Real.sqrt (ell * Real.cosh p.1)
  let ang := fun p : Plane => Real.sqrt ((ell * Real.cosh p.1)⁻¹)
  have hr : MemLp rad ∞ μ := full_collar_radial_sqrt_memLp_top ell R hell hR
  have ha : MemLp ang ∞ μ := physical_angular_sqrt_memLp_top ell (-R) R hell
  have hrSq (p : Plane) : rad p ^ 2 = ell * Real.cosh p.1 :=
    Real.sq_sqrt (mul_nonneg hell.le (Real.cosh_pos p.1).le)
  have haSq (p : Plane) : ang p ^ 2 = (ell * Real.cosh p.1)⁻¹ :=
    Real.sq_sqrt (inv_nonneg.mpr (mul_nonneg hell.le (Real.cosh_pos p.1).le))
  have hv0 : Tendsto (fun n => eLpNorm (s n - v) 2 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv
    · exact Eventually.of_forall fun _ => bot_le
    · exact Eventually.of_forall fun _ => le_trans (le_add_right le_rfl) (le_add_right le_rfl)
  have hx0 : Tendsto (fun n => eLpNorm (cylinderDX (s n) - gx) 2 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv
    · exact Eventually.of_forall fun _ => bot_le
    · exact Eventually.of_forall fun _ => le_trans (le_add_left le_rfl) (le_add_right le_rfl)
  have hy0 : Tendsto (fun n => eLpNorm (cylinderDY (s n) - gy) 2 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hconv
    · exact Eventually.of_forall fun _ => bot_le
    · exact Eventually.of_forall fun _ => le_add_left le_rfl
  have hmv (n : ℕ) : MemLp (s n) 2 μ := continuous_memLp_modeCell _ _ _ (hs n).1.continuous
  have hmx (n : ℕ) : MemLp (cylinderDX (s n)) 2 μ := continuous_memLp_modeCell _ _ _
    (((hs n).1.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hmy (n : ℕ) : MemLp (cylinderDY (s n)) 2 μ := continuous_memLp_modeCell _ _ _
    (((hs n).1.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hm := bounded_multiplier_L2_square_integral_tendsto μ rad hr s v hmv hv hv0
  have hxr := bounded_multiplier_L2_square_integral_tendsto μ rad hr
    (fun n => cylinderDX (s n)) gx hmx hx hx0
  have hyr := bounded_multiplier_L2_square_integral_tendsto μ ang ha
    (fun n => cylinderDY (s n)) gy hmy hy hy0
  simp only [hrSq] at hm hxr
  simp only [haSq] at hyr
  have hE (dx dy : Plane → ℂ) (hdx : MemLp dx 2 μ) (hdy : MemLp dy 2 μ) :
      (∫ p, cylinderWeakPhysicalDensity ell dx dy p ∂μ) =
        (∫ p, ell * Real.cosh p.1 * ‖dx p‖ ^ 2 ∂μ) +
          ∫ p, (ell * Real.cosh p.1)⁻¹ * ‖dy p‖ ^ 2 ∂μ := by
    apply integral_add
    · simpa only [hrSq] using bounded_multiplier_L2_square_integrable μ rad hr dx hdx
    · simpa only [haSq] using bounded_multiplier_L2_square_integrable μ ang ha dy hdy
  have heq (n : ℕ) : physicalCylinderEnergy ell (-R) R (s n) =
      (∫ p, ell * Real.cosh p.1 * ‖cylinderDX (s n) p‖ ^ 2 ∂μ) +
        ∫ p, (ell * Real.cosh p.1)⁻¹ * ‖cylinderDY (s n) p‖ ^ 2 ∂μ := by
    rw [← cylinder_C1_physical_energy ell (-R) R hell.ne' (neg_le_self hR) _ (hs n).1]
    exact hE _ _ (hmx n) (hmy n)
  have hEnergy : Tendsto (fun n => physicalCylinderEnergy ell (-R) R (s n)) atTop
      (𝓝 (∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂μ)) := by
    simp only [heq, hE gx gy hx hy]
    exact hxr.add hyr
  have hRight := circle_mean_limit_of_strong_trace s hs R qR hqR hR'
  have hLeft := circle_mean_limit_of_strong_trace s hs (-R) qL hqL hL
  exact le_of_tendsto_of_tendsto hm
    ((((hRight.norm.pow 2).add (hLeft.norm.pow 2)).const_mul _).add (hEnergy.const_mul 8))
    (Eventually.of_forall fun n => full_collar_C1_mass_le_mean_energy ell R hell hR hsmall
      (s n) (hs n).1 (hs n).2)

/-- The local mass comparison of (M.6) on the actual quotient collar.
The energy is the original weak covector energy on its injective lift. -/
theorem original_primitive_weak_full_collar_mass_le_mean_energy
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : Classes.Primitive Γ) (R : ℝ) (hR : 0 ≤ R)
    (hc : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hwidth : ∀ r ∈ Icc (-R) R, |r| < Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2)))
    (hsmall : Classes.length Γ c * Real.cosh R ≤ 1)
    (u : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (OrbitSurface.area Γ))
    (gx gy : Plane → ℂ) (hw : IsWeakGradient Γ u gx gy) (dx dy : Plane → ℂ)
    (qL qR : ℝ → ℂ) (ht : hasCylinderH1Traces (-R) R (originalPrimitivePullback Γ c u) dx dy qL qR) :
    let ell := Classes.length Γ c
    let S := (actualCutLiftFermiChart Γ c 1).symm '' (Ioo (-R) R ×ˢ Ico (0 : ℝ) 1)
    (∫ z in OrbitSurface.projection Γ '' S, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) ≤
      2 * ell * Real.sinh R *
        (‖∫ theta, qR theta ∂circleMeasure‖ ^ 2 + ‖∫ theta, qL theta ∂circleMeasure‖ ^ 2) +
        8 * (actualWeakPieceEnergy S gx gy).toReal := by
  let ell := Classes.length Γ c
  let A := actualCutLiftFrame Γ c 1
  let μ := modeCellMeasure (-R) R
  have hell : 0 < ell := Classes.length_pos Γ c
  have hx : MemLp dx 2 μ := ht.2.2.2.2.2.1
  have hy : MemLp dy 2 μ := ht.2.2.2.2.2.2.1
  have hM : AEStronglyMeasurable (cylinderWeakPhysicalDensity ell dx dy) μ :=
    ((continuous_const.mul (Real.continuous_cosh.comp continuous_fst)).aestronglyMeasurable.mul
      (hx.aestronglyMeasurable.norm.pow 2)).add
        (((continuous_conformal_density ell hell.ne').comp continuous_fst).aestronglyMeasurable.mul
          (hy.aestronglyMeasurable.norm.pow 2))
  have hopen : IsOpen (openCylinder (-R) R) :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  obtain ⟨hdx, hdy⟩ := weakGradientOn_unique hopen
    (originalPrimitive_weakGradient Γ c (-R) R u gx gy hw) ht.1
  have hsub : Ioo (-R) R ×ˢ Icc (0 : ℝ) 1 ⊆ openCylinder (-R) R := fun _ hp => hp.1
  have hdx' := ae_restrict_of_ae_restrict_of_subset hsub hdx
  have hdy' := ae_restrict_of_ae_restrict_of_subset hsub hdy
  let S := (actualCutLiftFermiChart Γ c 1).symm '' (Ioo (-R) R ×ˢ Ico (0 : ℝ) 1)
  have hE : (actualWeakPieceEnergy S gx gy).toReal =
      ∫ p, cylinderWeakPhysicalDensity ell dx dy p ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (cylinderWeakPhysicalDensity_nonneg ell hell dx dy)) hM]
    unfold S
    rw [actual_lift_open_cell_weak_energy_eq]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hdx',hdy'] with p hpx hpy
    change framedFermiWeakGradientX A ell gx gy p = dx p at hpx
    change framedFermiWeakGradientY A ell gx gy p = dy p at hpy
    change ENNReal.ofReal (cylinderWeakPhysicalDensity ell
      (framedFermiWeakGradientX A ell gx gy) (framedFermiWeakGradientY A ell gx gy) p) =
      ENNReal.ofReal (cylinderWeakPhysicalDensity ell dx dy p)
    unfold cylinderWeakPhysicalDensity
    rw [hpx, hpy]
  dsimp only
  rw [originalPrimitive_framed_mass_integral_eq Γ c (-R) R hc hwidth u hu, hE]
  exact physical_full_weak_collar_mass_le_mean_energy ell R hell hR hsmall
    (originalPrimitivePullback Γ c u) dx dy qL qR ht

/-- Construct the Sobolev boundary means of an actual finite-energy
function and bound its mass on the same quotient collar. -/
theorem original_primitive_full_collar_mass_on_weak_domain
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (c : Classes.Primitive Γ) (R : ℝ) (hR : 0 < R)
    (hc : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hwidth : ∀ r ∈ Icc (-R) R, |r| < Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2)))
    (hsmall : Classes.length Γ c * Real.cosh R ≤ 1)
    (u : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (OrbitSurface.area Γ))
    (gₓ gᵧ : Plane → ℂ) (hw : IsWeakGradient Γ u gₓ gᵧ)
    (hE : gradientEnergy Γ gₓ gᵧ < ⊤) :
    let ell := Classes.length Γ c
    let S := (actualCutLiftFermiChart Γ c 1).symm '' (Ioo (-R) R ×ˢ Ico (0 : ℝ) 1)
    ∃ dx dy : Plane → ℂ, ∃ qL qR : ℝ → ℂ,
      hasCylinderH1Traces (-R) R (originalPrimitivePullback Γ c u) dx dy qL qR ∧
      (∫ z in OrbitSurface.projection Γ '' S, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) ≤
        2 * ell * Real.sinh R *
          (‖∫ theta, qR theta ∂circleMeasure‖ ^ 2 + ‖∫ theta, qL theta ∂circleMeasure‖ ^ 2) +
          8 * (actualWeakPieceEnergy S gₓ gᵧ).toReal := by
  have hE' : energy Γ hG (hu.toLp u) < ⊤ := by
    rwa [ApprovedClassical.actual_form_dictionary Γ hG, weakEnergy_eq_gradientEnergy Γ hw]
  obtain ⟨v, hv, _, _, hL2, hError, _⟩ :=
    actual_original_finite_energy_compact_approximation Γ hG (hu.toLp u) hE'
  obtain ⟨dx,dy,qL,qR,ht,_,_⟩ := originalPrimitive_strong_H1_traces_of_form_approximation
    Γ hG c (-R) R hc (by linarith) hwidth u hu v hv hL2 hError
  exact ⟨dx, dy, qL, qR, ht, original_primitive_weak_full_collar_mass_le_mean_energy
    Γ c R hR.le hc hwidth hsmall u hu gₓ gᵧ hw dx dy qL qR ht⟩

end WP.V5.Stage1.FermiCollar
