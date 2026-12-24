import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.GreenAbelPrimitiveOrbital
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.GreenAbelEulerWeight
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventHyperbolicTail
import Papers.WP.Proof.Spectral.Huang.AmbientSource.ActualHyperbolicOrbitalRow
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! The Green orbital term on the literal original cyclic quotient. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.V5.AmbientSpectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.ShortCollarSelection
open WP.V5.Stage1.FermiCollar WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates

namespace WP.V5.Spectral.SchulzeExact

private def greenFermiDistance (v u : ℝ) : ℝ :=
  Real.arcosh (Real.cosh v + (Real.cosh v - 1) * u ^ 2)

private theorem green_fermi_distance_arg_gt_one (v : ℝ) (hv : 0 < v) (u : ℝ) :
    1 < Real.cosh v + (Real.cosh v - 1) * u ^ 2 := by
  have hC := Real.one_lt_cosh.mpr hv.ne'
  exact hC.trans_le (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hC.le) (sq_nonneg _)))

private theorem green_fermi_distance_pos (v : ℝ) (hv : 0 < v) (u : ℝ) :
    0 < greenFermiDistance v u :=
  Real.arcosh_pos (green_fermi_distance_arg_gt_one v hv u)

private theorem green_fermi_distance_continuous (v : ℝ) (hv : 0 < v) :
    Continuous (greenFermiDistance v) :=
  Real.continuousOn_arcosh.comp_continuous (by fun_prop)
    (fun u => (green_fermi_distance_arg_gt_one v hv u).le)

private theorem green_fermi_length_area (v : ℝ) :
    Real.cosh v - 1 = 2 * Real.sinh (v/2)^2 := by
  have hV := Real.cosh_two_mul (v/2)
  rw [show 2*(v/2) = v by ring] at hV
  nlinarith only [hV,Real.cosh_sq_sub_sinh_sq (v/2)]

private theorem transverse_sinh_integral (g : ℝ → ℂ) (hg : Integrable g) :
    Integrable (fun r => Real.cosh r • g (Real.sinh r)) ∧
      (∫ r, Real.cosh r • g (Real.sinh r)) = ∫ u, g u := by
  have hS : Real.sinh '' (univ : Set ℝ) = univ := by
    rw [image_univ]
    exact range_eq_univ.mpr (fun u => ⟨Real.arsinh u,Real.sinh_arsinh u⟩)
  have hD (r : ℝ) : HasDerivWithinAt Real.sinh (Real.cosh r) univ r :=
    (Real.hasDerivAt_sinh r).hasDerivWithinAt
  have hI := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
    (fun r _ => hD r) Real.sinh_strictMono.injective.injOn g
  have hEq := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun r _ => hD r) Real.sinh_strictMono.injective.injOn g
  rw [hS,integrableOn_univ,integrableOn_univ] at hI
  rw [hS,setIntegral_univ,setIntegral_univ] at hEq
  simp only [abs_of_pos (Real.cosh_pos _)] at hI hEq
  exact ⟨hI.mp hg,hEq.symm⟩

private theorem complex_green_axial_period (L : ℝ) (hL : 0 < L) (g : ℝ → ℂ)
    (hg : Integrable (fun r => Real.cosh r • g r)) :
    IntegrableOn (fun p => g p.1) fullAxialPeriod (physicalFermiArea L) ∧
      (∫ p in fullAxialPeriod, g p.1 ∂physicalFermiArea L) =
        L • ∫ r, Real.cosh r • g r := by
  let qMeasure := (volume : Measure ℝ).restrict (Ico 0 1)
  have hμ : qMeasure univ = 1 := by simp [qMeasure,Real.volume_Ico]
  letI : IsFiniteMeasure qMeasure := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  have hd : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (L * Real.cosh p.1)) := by fun_prop
  have hS : MeasurableSet fullAxialPeriod := MeasurableSet.univ.prod measurableSet_Ico
  have hScale (p : ℝ × ℝ) : (L * Real.cosh p.1) • g p.1 = L • (Real.cosh p.1 • g p.1) :=
    mul_smul L (Real.cosh p.1) (g p.1)
  have hI : Integrable (fun p : ℝ × ℝ => (L * Real.cosh p.1) • g p.1) (volume.prod qMeasure) := by
    simp_rw [hScale]
    have hLg : Integrable (fun r => L • (Real.cosh r • g r)) := by
      simpa only [Complex.real_smul] using hg.const_mul (L : ℂ)
    exact hLg.comp_fst qMeasure
  refine ⟨?_,?_⟩
  · unfold IntegrableOn physicalFermiArea
    rw [restrict_withDensity hS]
    apply (integrable_withDensity_iff_integrable_smul' hd
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
    simp_rw [ENNReal.toReal_ofReal (mul_nonneg hL.le (Real.cosh_pos _).le)]
    unfold fullAxialPeriod
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
    exact hI
  · rw [physicalFermiArea,setIntegral_withDensity_eq_setIntegral_toReal_smul hd
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) _ hS]
    simp_rw [ENNReal.toReal_ofReal (mul_nonneg hL.le (Real.cosh_pos _).le)]
    unfold fullAxialPeriod
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ,integral_prod _ hI]
    simp_rw [integral_const,Measure.real_def]
    simp only [hμ,ENNReal.toReal_one,one_smul]
    simp_rw [mul_smul,integral_smul]

/-- Integration across the complete physical Fermi period with the original
length and radial Jacobian. -/
theorem complex_green_axial_period_integral (L : ℝ) (hL : 0 < L) (g : ℝ → ℂ)
    (hg : Integrable (fun r => Real.cosh r • g r)) :
    IntegrableOn (fun p => g p.1) fullAxialPeriod (physicalFermiArea L) ∧
      (∫ p in fullAxialPeriod, g p.1 ∂physicalFermiArea L) =
        L • ∫ r, Real.cosh r • g r :=
  complex_green_axial_period L hL g hg

variable (A : SL(2,ℝ)) (hA : 2 < |Matrix.trace A.val|)

/-- The original Green kernel of one positive power on the true
oriented cyclic quotient. -/
def cyclicHyperbolicGreenKernel (s : ℝ) (k : ℕ) (q : OrbitSurface (Subgroup.zpowers A)) : ℂ :=
  freeHyperbolicGreenProfile (s : ℂ)
    (greenFermiDistance ((k : ℝ) * translationLength A) (Real.sinh (axialCyclicRadius A hA q)))

/-- The prescribed cyclic Green function evaluates the actual original
deck repetition displacement. -/
theorem cyclic_hyperbolic_green_projection (s : ℝ) (k : ℕ) (z : ℍ) :
    cyclicHyperbolicGreenKernel A hA s k (OrbitSurface.projection (Subgroup.zpowers A) z) =
      freeHyperbolicGreenProfile (s : ℂ) (dist z (A^k • z)) := by
  let v := (k : ℝ) * translationLength A
  let p := axialFermiChart A hA z
  have hd := actual_cyclic_frame_cosh_power_displacement A hA k p
  dsimp only at hd
  rw [(axialFermiChart A hA).symm_apply_apply] at hd
  change freeHyperbolicGreenProfile (s : ℂ) (greenFermiDistance v (Real.sinh p.1)) = _
  congr 1
  rw [greenFermiDistance,green_fermi_length_area v,← hd,Real.arcosh_cosh dist_nonneg]

/-- Exact full period for the real original Green resolvent at one
oriented primitive repetition, with the original physical length. -/
theorem actual_hyperbolic_green_orbital_row (s : ℝ) (hs : 1 < s) (k : ℕ) (hk : 0 < k) :
    let _ := cyclic_discreteTopology A hA
    let _ := cyclic_isCancelSMul A hA
    let L := translationLength A
    let v := (k : ℝ) * L
    Integrable (cyclicHyperbolicGreenKernel A hA s k) (OrbitSurface.area (Subgroup.zpowers A)) ∧
      (∫ x, cyclicHyperbolicGreenKernel A hA s k x ∂OrbitSurface.area (Subgroup.zpowers A)) =
        (((L * Real.exp (-(s-1/2)*v) / ((2*s-1) * (2 * Real.sinh (v/2)))) : ℝ) : ℂ) := by
  dsimp only
  letI : DiscreteTopology (Subgroup.zpowers A) := cyclic_discreteTopology A hA
  letI : IsCancelSMul (Subgroup.zpowers A) ℍ := cyclic_isCancelSMul A hA
  let L := translationLength A
  let v := (k : ℝ) * L
  let d := greenFermiDistance v
  let G (x : ℝ) := freeHyperbolicGreenProfile (s : ℂ) (d x)
  let g (r : ℝ) := G (Real.sinh r)
  have hL : 0 < L := translationLength_pos A hA
  have hv : 0 < v := mul_pos (by exact_mod_cast hk) hL
  have hd : Continuous d := green_fermi_distance_continuous v hv
  have hdp (u : ℝ) : 0 < d u := green_fermi_distance_pos v hv u
  have hCos (u : ℝ) : Real.cosh (d u) = Real.cosh v + (Real.cosh v - 1) * u^2 :=
    Real.cosh_arcosh (green_fermi_distance_arg_gt_one v hv u).le
  obtain ⟨hGint,hG⟩ := free_hyperbolic_green_primitive_orbital s v hs hv d hd hdp hCos
  have hF := transverse_sinh_integral G hGint
  have hPeriod := complex_green_axial_period L hL g hF.1
  have hM : Continuous (cyclicHyperbolicGreenKernel A hA s k) := by
    have hC : ContinuousOn (freeHyperbolicGreenProfile (s : ℂ)) (Ioi (0 : ℝ)) :=
      fun r hr => (free_hyperbolic_green_profile_hasDerivAt s r (zero_lt_one.trans hs) hr
        ).continuousAt.continuousWithinAt
    exact hC.comp_continuous (hd.comp (Real.continuous_sinh.comp (axialCyclicRadius_continuous A hA)))
      (fun q => hdp _)
  have hMP := axialFullPeriod_measurePreserving A hA
  have he : (fun p => cyclicHyperbolicGreenKernel A hA s k (axialCyclicProjection A hA p)) =
      fun p => g p.1 := by
    funext p
    change g ((axialFermiChart A hA ((axialFermiChart A hA).symm p)).1) = g p.1
    rw [Homeomorph.apply_symm_apply]
  refine ⟨?_,?_⟩
  · rw [← hMP.map_eq,integrable_map_measure hM.aestronglyMeasurable hMP.measurable.aemeasurable]
    change IntegrableOn (fun p => cyclicHyperbolicGreenKernel A hA s k (axialCyclicProjection A hA p))
      fullAxialPeriod (physicalFermiArea L)
    rw [he]
    exact hPeriod.1
  · rw [← hMP.map_eq,integral_map hMP.measurable.aemeasurable hM.aestronglyMeasurable,
      he,hPeriod.2,hF.2,hG,Complex.real_smul,← Complex.ofReal_mul]
    congr 1
    exact (mul_div_assoc L _ _).symm

/-- The native cyclic Green orbital term, with the resolvent's spectral
multiplier, is the physical Euler weight of the same oriented repetition. -/
theorem actual_hyperbolic_green_euler_repetition (s : ℝ) (hs : 1 < s) (k : ℕ) (hk : 0 < k) :
    let _ := cyclic_discreteTopology A hA
    let _ := cyclic_isCancelSMul A hA
    let L := translationLength A
    let v := (k : ℝ) * L
    ((2*s-1 : ℝ) : ℂ) *
      (∫ x, cyclicHyperbolicGreenKernel A hA s k x ∂OrbitSurface.area (Subgroup.zpowers A)) =
        (((L * Real.exp (-s*v) / (1 - Real.exp (-v))) : ℝ) : ℂ) := by
  let L := translationLength A
  let v := (k : ℝ) * L
  have hL : 0 < L := translationLength_pos A hA
  have hv : 0 < v := mul_pos (by exact_mod_cast hk) hL
  have hOrb := (actual_hyperbolic_green_orbital_row A hA s hs k hk).2
  dsimp only
  rw [hOrb,← Complex.ofReal_mul]
  exact congrArg (fun x : ℝ => (x : ℂ)) (green_abel_orbital_euler_weight s L v hs hv)

end WP.V5.Spectral.SchulzeExact
