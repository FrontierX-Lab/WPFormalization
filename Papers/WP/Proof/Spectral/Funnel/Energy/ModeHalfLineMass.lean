import Papers.WP.Proof.Spectral.Funnel.Energy.ModeHalfLine
import Papers.WP.Proof.Geometry.ActualCyclicCollarH1.ActualCyclicPieceL2
import Mathlib.MeasureTheory.Integral.Prod

/-! The original physical area on a single embedded funnel period gives
the transformed L² norm of each actual Fourier coefficient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory Filter
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The embedded Fermi period cell has its original weighted L² mass,
including the physical density and the restriction of actual quotient area. -/
theorem actual_Fermi_cell_square_mass_of_memLp
    (u : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (OrbitSurface.area Γ))
    (gamma : Γ) (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|) (a : ℝ)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (gamma : SL(2, ℝ)) hgamma).symm '' (Ioi a ×ˢ Ico (0 : ℝ) 1))) :
    let s := translationLength (gamma : SL(2, ℝ))
    let v := complexConjugatedFermiPullback Γ u (conjugator gamma hgamma) s
    let density := fun p : ℝ × ℝ => (s * Real.cosh p.1) * ‖v p‖ ^ 2
    let cell := (axialFermiChart (gamma : SL(2, ℝ)) hgamma).symm '' (Ioi a ×ˢ Ico (0 : ℝ) 1)
    let μ := (volume.restrict (Ioi a)).prod (volume.restrict (Ico (0 : ℝ) 1))
    Integrable density μ ∧
      (∫ p, density p ∂μ) =
      ∫ z in (OrbitSurface.projection Γ '' cell), ‖u z‖ ^ 2 ∂OrbitSurface.area Γ := by
  dsimp only
  let s := translationLength (gamma : SL(2, ℝ))
  let e := (axialFermiChart (gamma : SL(2, ℝ)) hgamma).symm
  let v := complexConjugatedFermiPullback Γ u (conjugator gamma hgamma) s
  let S := Ioi a ×ˢ Ico (0 : ℝ) 1
  let X := e '' S
  have hs : 0 < s := translationLength_pos _ hgamma
  have hS : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ico
  have hX : MeasurableSet X := e.measurableEmbedding.measurableSet_image.mpr hS
  have hP := OrbitSurface.measurePreserving_projection_area_restrict Γ hX hinj
  have hF : MeasurePreserving e ((physicalFermiArea s).restrict S) (volume.restrict X) := by
    refine ⟨e.continuous.measurable, ?_⟩
    have hmap := e.measurableEmbedding.restrict_map (physicalFermiArea s) X
    rw [(axialFermiChart_symm_measurePreserving _ hgamma).map_eq,
      show e ⁻¹' X = S from Set.preimage_image_eq _ e.injective] at hmap
    exact hmap.symm
  have huInt : Integrable (fun x => ‖u x‖ ^ 2) (OrbitSurface.area Γ) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hLift := hF.integrable_comp_of_integrable
    (hP.integrable_comp_of_integrable huInt.integrableOn)
  have hEq (p : ℝ × ℝ) : u (OrbitSurface.projection Γ (e p)) = v p := by
    have he : e p = conjugator gamma hgamma • fermiPoint p.1 (s * p.2) := by
      apply (axialFermiChart (gamma : SL(2, ℝ)) hgamma).injective
      rw [show axialFermiChart (gamma : SL(2, ℝ)) hgamma (e p) = p from
        (axialFermiChart (gamma : SL(2, ℝ)) hgamma).apply_symm_apply p, axialFermiChart_frame]
    rw [he]
    rfl
  have hMass : Integrable (fun p => ‖v p‖ ^ 2) ((physicalFermiArea s).restrict S) :=
    hLift.congr (Eventually.of_forall fun p => by
      change ‖u (OrbitSurface.projection Γ (e p))‖ ^ 2 = _
      rw [hEq])
  rw [physicalFermiArea, restrict_withDensity hS] at hMass
  have hWeighted := (integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hMass
  have hPos (p : ℝ × ℝ) : 0 ≤ s * Real.cosh p.1 := (mul_pos hs (Real.cosh_pos p.1)).le
  have hW : Integrable (fun p : ℝ × ℝ => (s * Real.cosh p.1) * ‖v p‖ ^ 2)
      ((volume.restrict (Ioi a)).prod (volume.restrict (Ico (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    change Integrable _ (volume.restrict S)
    simpa only [ENNReal.toReal_ofReal (hPos _), smul_eq_mul] using hWeighted
  refine ⟨hW, ?_⟩
  have hDensity (p : ℝ × ℝ) : ENNReal.toReal (ENNReal.ofReal (s * Real.cosh p.1)) = s * Real.cosh p.1 :=
    ENNReal.toReal_ofReal (hPos p)
  have hmeasure : ((volume.restrict (Ioi a)).prod (volume.restrict (Ico (0 : ℝ) 1))) =
      volume.restrict S := by rw [Measure.prod_restrict]; rfl
  rw [hmeasure]
  have heq : (∫ p, ‖v p‖ ^ 2 ∂ (volume.restrict S).withDensity
      (fun p => ENNReal.ofReal (s * Real.cosh p.1))) =
      ∫ p, (s * Real.cosh p.1) * ‖v p‖ ^ 2 ∂volume.restrict S := by
    simpa only [hDensity, smul_eq_mul] using
      integral_withDensity_eq_integral_toReal_smul (μ := volume.restrict S)
        (f := fun p => ENNReal.ofReal (s * Real.cosh p.1))
        (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun p => ‖v p‖ ^ 2)
  rw [← heq, ← restrict_withDensity hS]
  have hCom := hP.comp hF
  calc
    _ = ∫ p, ‖u (OrbitSurface.projection Γ (e p))‖ ^ 2 ∂(physicalFermiArea s).restrict S :=
      integral_congr_ae (Eventually.of_forall fun p => by
        change ‖v p‖ ^ 2 = ‖u (OrbitSurface.projection Γ (e p))‖ ^ 2
        rw [hEq])
    _ = _ := by
      rw [← hCom.map_eq]
      symm
      apply integral_map hCom.measurable.aemeasurable
      rw [hCom.map_eq]
      exact huInt.integrableOn.aestronglyMeasurable

/-- The embedded Fermi period cell has its original weighted L² mass,
including the physical density and the restriction of actual quotient area. -/
theorem actual_Fermi_cell_square_mass
    (u : ActualPDE.Surface Γ → ℂ) (β : ℝ) (hu : ActualPDE.IsEigenSection Γ β u)
    (gamma : Γ) (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|) (a : ℝ)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (gamma : SL(2, ℝ)) hgamma).symm '' (Ioi a ×ˢ Ico (0 : ℝ) 1))) :
    let s := translationLength (gamma : SL(2, ℝ))
    let v := complexConjugatedFermiPullback Γ u (conjugator gamma hgamma) s
    let density := fun p : ℝ × ℝ => (s * Real.cosh p.1) * ‖v p‖ ^ 2
    let cell := (axialFermiChart (gamma : SL(2, ℝ)) hgamma).symm '' (Ioi a ×ˢ Ico (0 : ℝ) 1)
    let μ := (volume.restrict (Ioi a)).prod (volume.restrict (Ico (0 : ℝ) 1))
    Integrable density μ ∧
      (∫ p, density p ∂μ) =
      ∫ z in (OrbitSurface.projection Γ '' cell), ‖u z‖ ^ 2 ∂OrbitSurface.area Γ := by
  simpa only using actual_Fermi_cell_square_mass_of_memLp Γ u hu.1.2 gamma hgamma a hinj

/-- A full radial half-line in one injective period cell inherits true L²
from the same original eigenfunction. Fubini and the actual angular Bessel
bound give square integrability of every mode after area conjugation. -/
theorem actual_mode_halfLine_L2_of_injective_cell
    (u : ActualPDE.Surface Γ → ℂ) (β : ℝ) (hu : ActualPDE.IsEigenSection Γ β u)
    (gamma : Γ) (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|)
    (m : ℤ) (a : ℝ)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (gamma : SL(2, ℝ)) hgamma).symm '' (Ioi a ×ˢ Ico (0 : ℝ) 1))) :
    let s := translationLength (gamma : SL(2, ℝ))
    let v := complexConjugatedFermiPullback Γ u (conjugator gamma hgamma) s
    let b := fun r => Real.sqrt (s * Real.cosh r) • actualRadialCoefficient v m r
    IntegrableOn (fun r => ‖b r‖ ^ 2) (Ioi a) := by
  dsimp only
  let s := translationLength (gamma : SL(2, ℝ))
  let v := complexConjugatedFermiPullback Γ u (conjugator gamma hgamma) s
  have hs : 0 < s := translationLength_pos _ hgamma
  have hWE := (actual_Fermi_cell_square_mass Γ u β hu gamma hgamma a hinj).1
  have hRad := hWE.integral_prod_left
  have hv := (actual_fermi_pullback_contDiff Γ u β hu (conjugator gamma hgamma) s hs).continuous
  have hCf := continuous_actualCoefficientIntegral v hv m
  have hB (r : ℝ) : ‖actualRadialCoefficient v m r‖ ^ 2 ≤
      ∫ θ in Ico (0 : ℝ) 1, ‖v (r, θ)‖ ^ 2 := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have h := actualCircleCoefficients_bessel {m} (fun θ => v (r, θ))
      (hv.comp (continuous_const.prodMk continuous_id))
    simpa only [Finset.sum_singleton, actualRadialCoefficient] using h
  change Integrable (fun r => ‖Real.sqrt (s * Real.cosh r) • actualRadialCoefficient v m r‖ ^ 2)
    (volume.restrict (Ioi a))
  apply Integrable.mono' hRad
    ((((continuous_const.mul Real.continuous_cosh).sqrt.smul hCf).norm.pow 2).aestronglyMeasurable)
  filter_upwards with r
  change ‖‖Real.sqrt (s * Real.cosh r) • actualRadialCoefficient v m r‖ ^ 2‖ ≤
    ∫ θ in Ico (0 : ℝ) 1, (s * Real.cosh r) * ‖v (r, θ)‖ ^ 2
  have hsr : 0 ≤ s * Real.cosh r := (mul_pos hs (Real.cosh_pos r)).le
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt hsr, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hB r) hsr

/-- The original mode has finite transformed H¹ energy and the sharp
decay estimate on any identified injective physical end. -/
theorem actual_eigenfunction_mode_halfLine_of_injective_cell
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1 / 4 - k ^ 2) u) (gamma : Γ)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|) (m : ℤ) (a : ℝ)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (gamma : SL(2, ℝ)) hgamma).symm '' (Ioi a ×ˢ Ico (0 : ℝ) 1))) :
    let s := translationLength (gamma : SL(2, ℝ))
    let v := complexConjugatedFermiPullback Γ u (conjugator gamma hgamma) s
    let b := fun r => Real.sqrt (s * Real.cosh r) • actualRadialCoefficient v m r
    IntegrableOn (fun r => ‖b r‖ ^ 2) (Ioi a) ∧
      IntegrableOn (fun r => ‖deriv b r‖ ^ 2) (Ioi a) ∧
      ∀ r ≥ a, ∀ t ≥ 0, ‖b (r + t)‖ ≤ Real.exp (-k * t) * ‖b r‖ := by
  dsimp only
  have h := actual_mode_halfLine_L2_of_injective_cell Γ u _ hu gamma hgamma m a hinj
  exact ⟨h, actual_eigenfunction_mode_halfLine Γ u k hk hu gamma hgamma m a h⟩

end WP.V5.Spectral.FunnelModes
