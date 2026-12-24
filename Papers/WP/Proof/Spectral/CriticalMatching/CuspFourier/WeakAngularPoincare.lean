import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Papers.WP.Proof.Geometry.ActualComplexHalfCollarMass.CircleMassPoincare
import Papers.WP.Proof.Geometry.ActualWeakOuterFourier.OriginalL2CoefficientContinuity
import Papers.WP.Proof.Geometry.ActualWeakOuterFourier.OriginalL2Multiplier
import Papers.WP.Proof.Geometry.ActualCuspRadialEnergy.Derivative

/-! Period-one angular Poincaré on the weak closure of the smooth periodic
functions. The full literal mean and the sharp constant survive the limit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CuspFourier
open WP.V5.Stage1.FermiCollar

/-- The sharp angular estimate passes through the actual L² limits of both
the functions and their angular derivatives. Neither limit needs a
continuous representative. -/
theorem weak_angular_mass_le_mean_energy (f d : ℝ → ℂ) (seq : ℕ → ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hd : MemLp d 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hs : ∀ n, ContDiff ℝ 1 (seq n)) (hp : ∀ n, seq n 1 = seq n 0)
    (hconv : Tendsto (fun n => eLpNorm (seq n - f) 2
      (volume.restrict (Ioc (0 : ℝ) 1))) atTop (𝓝 0))
    (hderiv : Tendsto (fun n => eLpNorm (deriv (seq n) - d) 2
      (volume.restrict (Ioc (0 : ℝ) 1))) atTop (𝓝 0)) :
    (∫ theta in (0 : ℝ)..1, ‖f theta‖ ^ 2) ≤
      ‖∫ theta in (0 : ℝ)..1, f theta‖ ^ 2 +
        ((2 * Real.pi) ^ 2)⁻¹ * ∫ theta in (0 : ℝ)..1, ‖d theta‖ ^ 2 := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  have continuous_memLp (g : ℝ → ℂ) (hg : Continuous g) : MemLp g 2 μ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
      ((hg.norm.pow 2).intervalIntegrable 0 1).1
  have hsLp (n : ℕ) : MemLp (seq n) 2 μ := continuous_memLp _ (hs n).continuous
  have hdLp (n : ℕ) : MemLp (deriv (seq n)) 2 μ :=
    continuous_memLp _ ((hs n).continuous_deriv le_rfl)
  have h₁ : MemLp (fun _ : ℝ => (1 : ℝ)) ∞ μ := memLp_const _
  have hm := bounded_multiplier_L2_square_integral_tendsto μ (fun _ : ℝ => 1) h₁
    seq f hsLp hf hconv
  have he := bounded_multiplier_L2_square_integral_tendsto μ (fun _ : ℝ => 1) h₁
    (fun n => deriv (seq n)) d hdLp hd hderiv
  have hcoef := actualCircleCoefficient_tendsto_of_L2_trace seq f hsLp hf
    (by rwa [← restrict_Ioc_eq_restrict_Icc (a := (0 : ℝ)) (b := 1)]) 0
  simp [actualCircleCoefficient, circleMode] at hcoef
  have hmean := hcoef.norm.pow 2
  simp only [one_pow, one_mul, μ, ← intervalIntegral.integral_of_le zero_le_one] at hm he
  exact le_of_tendsto_of_tendsto hm (hmean.add (he.const_mul (((2 * Real.pi) ^ 2)⁻¹)))
    (Eventually.of_forall fun n => actual_circle_C1_mass_le_mean_energy (seq n) (hs n) (hp n))

open WP.V5.Task2.CriticalMoving WP.V5.Spectral.CuspRadialEnergy
open WP.V5.Spectral.CuspPhysicalArea

/-- The smooth approximants on the actual quotient restrict to genuine
period-one functions with the literal angular derivative in the cusp frame. -/
theorem original_cusp_c1_angular_slice (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)
    (j : Fin C.count) (f : ActualPDE.Surface Γ → ℂ)
    (hf : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) UpperHalfPlane.upperHalfPlaneSet)
    {y : ℝ} (hy : 0 < y) :
    ContDiff ℝ 1 (fun x => Cusps.pullback C f j x y) ∧
      Cusps.pullback C f j 1 y = Cusps.pullback C f j 0 y ∧
      ∀ x, deriv (fun t => Cusps.pullback C f j t y) x =
        fderiv ℝ (frameLift Γ f (C.scaling j)) (physicalCoordinate 0 (x, y)) 1 := by
  have hcoord (x : ℝ) : physicalCoordinate 0 (x, y) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    simpa [physicalCoordinate] using hy
  have hcomp : (fun x => Cusps.pullback C f j x y) =
      (frameLift Γ f (C.scaling j) ∘ fun x => physicalCoordinate 0 (x, y)) := by
    funext x
    simp only [Function.comp_apply, frameLift_physical,
      physicalPoint_upperPoint 0 (x, y) (by simpa using hy), Cusps.pullback,
      dite_eq_left hy, Cusps.horocyclePoint, zero_add]
  have hcoordDiff : ContDiff ℝ 1 (fun x => physicalCoordinate 0 (x, y)) := by
    change ContDiff ℝ 1 (fun x => Complex.ofRealCLM x + ((0 + y : ℝ) : ℂ) * Complex.I)
    exact Complex.ofRealCLM.contDiff.add contDiff_const
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomp]
    exact contDiffOn_univ.mp ((frameLift_contDiffOn Γ f (C.scaling j) hf).comp
      hcoordDiff.contDiffOn (fun x _ => hcoord x))
  · simpa only [Cusps.pullback, dite_eq_left hy, zero_add] using
      congrArg f (C.periodOne j 0 ⟨y, hy⟩)
  · intro x
    rw [hcomp]
    have hd : DifferentiableAt ℝ (frameLift Γ f (C.scaling j)) (physicalCoordinate 0 (x, y)) :=
      ((frameLift_contDiffOn Γ f (C.scaling j) hf).differentiableOn (by norm_num)).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (hcoord x))
    have hx : HasDerivAt (fun t => physicalCoordinate 0 (t, y)) 1 x := by
      simpa [physicalCoordinate] using
        (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
    exact (hd.hasFDerivAt.comp_hasDerivAt x hx).deriv

private theorem real_square_eLpNorm {μ : Measure ℝ} {u : ℝ → ℂ} (hu : MemLp u 2 μ) :
    eLpNorm u 2 μ = (ENNReal.ofReal (∫ x, ‖u x‖ ^ 2 ∂μ)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)
      (Eventually.of_forall fun _ => sq_nonneg _)]
  norm_num

theorem ae_slice_memLp {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun x => f (x, y)) 2 μ := by
  filter_upwards [hf.aestronglyMeasurable.prodMk_right,
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).prod_left_ae] with y hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

theorem exists_ae_L2_slice_subsequence (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (seq : ℕ → ℝ × ℝ → ℂ) (f : ℝ × ℝ → ℂ)
    (hs : ∀ n, MemLp (seq n) 2 (μ.prod ν)) (hf : MemLp f 2 (μ.prod ν))
    (hconv : Tendsto (fun n => eLpNorm (seq n - f) 2 (μ.prod ν)) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ y ∂ν,
      Tendsto (fun n => eLpNorm (fun x => seq (ns n) (x, y) - f (x, y)) 2 μ)
        atTop (𝓝 0) := by
  let G (n : ℕ) (p : ℝ × ℝ) : ℝ := ‖seq n p - f p‖ ^ 2
  let E (n : ℕ) (y : ℝ) : ℝ := ∫ x, G n (x, y) ∂μ
  have hG (n : ℕ) : Integrable (G n) (μ.prod ν) := by
    have hn := (hs n).sub hf
    exact (memLp_two_iff_integrable_sq_norm hn.aestronglyMeasurable).mp hn
  have hE (n : ℕ) : Integrable (E n) ν := (hG n).integral_prod_right
  have hEpos (n : ℕ) (y : ℝ) : 0 ≤ E n y := integral_nonneg fun _ => sq_nonneg _
  have hEz (n : ℕ) : eLpNorm (E n - 0) 1 ν = ENNReal.ofReal (∫ p, G n p ∂μ.prod ν) := by
    rw [sub_zero, eLpNorm_one_eq_lintegral_enorm (hE n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hE n), integral_prod_symm _ (hG n)]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun y => Real.norm_of_nonneg (hEpos n y))
  have h₁ : MemLp (fun _ : ℝ × ℝ => (1 : ℝ)) ∞ (μ.prod ν) := memLp_const _
  have hSq := bounded_multiplier_L2_square_integral_tendsto (μ.prod ν) (fun _ => 1) h₁
    (fun n => seq n - f) 0 (fun n => (hs n).sub hf) (by exact MemLp.zero) (by simpa using hconv)
  simp only [one_pow, one_mul, Pi.zero_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    integral_zero] at hSq
  have hz : Tendsto (fun n => eLpNorm (E n - 0) 1 ν) atTop (𝓝 0) := by
    simpa only [hEz, ENNReal.ofReal_zero, Function.comp_def, G, Pi.sub_apply] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hSq
  obtain ⟨ns, hmono, hLim⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hz).exists_seq_tendsto_ae
  refine ⟨ns, hmono, ?_⟩
  have hnAE : ∀ᵐ y ∂ν, ∀ n, MemLp (fun x => seq (ns n) (x, y)) 2 μ :=
    ae_all_iff.mpr fun n => ae_slice_memLp (hs (ns n))
  filter_upwards [hLim, hnAE, ae_slice_memLp hf] with y hlim hn hfy
  have hExp (n : ℕ) : eLpNorm (fun x => seq (ns n) (x, y) - f (x, y)) 2 μ =
      (ENNReal.ofReal (E (ns n) y)) ^ (1 / 2 : ℝ) := real_square_eLpNorm ((hn n).sub hfy)
  have hOfReal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  simpa only [hExp, Pi.zero_apply, Function.comp_def, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos
      (by norm_num : (0 : ℝ) < 1 / 2)] using hOfReal.ennrpow_const (1 / 2 : ℝ)


/-- Strong angular H¹ approximation on a full period band implies the
period-one energy inequality at almost every height. The subsequences and
the joint slice integrability come from Fubini and strong L² convergence. -/
theorem ae_weak_angular_mass_le_mean_energy (ν : Measure ℝ) [IsFiniteMeasure ν]
    (f d : ℝ × ℝ → ℂ) (seq dseq : ℕ → ℝ × ℝ → ℂ)
    (hf : MemLp f 2 ((volume.restrict (Ioc (0 : ℝ) 1)).prod ν))
    (hd : MemLp d 2 ((volume.restrict (Ioc (0 : ℝ) 1)).prod ν))
    (hs : ∀ n, MemLp (seq n) 2 ((volume.restrict (Ioc (0 : ℝ) 1)).prod ν))
    (hds : ∀ n, MemLp (dseq n) 2 ((volume.restrict (Ioc (0 : ℝ) 1)).prod ν))
    (hC : ∀ᵐ y ∂ν, ∀ n, ContDiff ℝ 1 (fun x => seq n (x, y)) ∧
      seq n (1, y) = seq n (0, y) ∧ ∀ x, deriv (fun t => seq n (t, y)) x = dseq n (x, y))
    (hconv : Tendsto (fun n => eLpNorm (seq n - f) 2
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod ν)) atTop (𝓝 0))
    (hdconv : Tendsto (fun n => eLpNorm (dseq n - d) 2
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod ν)) atTop (𝓝 0)) :
    ∀ᵐ y ∂ν, (∫ x in (0 : ℝ)..1, ‖f (x, y)‖ ^ 2) ≤
      ‖∫ x in (0 : ℝ)..1, f (x, y)‖ ^ 2 +
        ((2 * Real.pi) ^ 2)⁻¹ * ∫ x in (0 : ℝ)..1, ‖d (x, y)‖ ^ 2 := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  obtain ⟨ns, hmono, hfLim⟩ := exists_ae_L2_slice_subsequence μ ν seq f hs hf hconv
  obtain ⟨ns', hmono', hdLim⟩ := exists_ae_L2_slice_subsequence μ ν (dseq ∘ ns) d
    (fun n => hds (ns n)) hd (hdconv.comp hmono.tendsto_atTop)
  filter_upwards [hC, hfLim, hdLim, ae_slice_memLp hf, ae_slice_memLp hd] with y hCy hfy hdy hFm hDm
  refine weak_angular_mass_le_mean_energy (fun x => f (x, y)) (fun x => d (x, y))
    (fun n x => seq (ns (ns' n)) (x, y)) hFm hDm
    (fun n => (hCy (ns (ns' n))).1) (fun n => (hCy (ns (ns' n))).2.1) ?_ ?_
  · exact hfy.comp hmono'.tendsto_atTop
  · have hDeriv (n : ℕ) : deriv (fun x => seq (ns (ns' n)) (x, y)) =
        fun x => dseq (ns (ns' n)) (x, y) := funext (hCy _).2.2
    change Tendsto (fun n => eLpNorm (fun x => deriv (fun t => seq (ns (ns' n)) (t, y)) x -
      d (x, y)) 2 μ) atTop (𝓝 0)
    simpa only [hDeriv, Function.comp_apply] using hdy

/-- The sharp zero-period estimate summed using a nonnegative height weight.
For the physical weight `y⁻²` and lower height `1 / b`, the bound is `b²`. -/
theorem weighted_zero_angular_band_mass (ν : Measure ℝ) [SFinite ν]
    (f d : ℝ × ℝ → ℂ) (w : ℝ → ℝ≥0∞) (hw : Measurable w) (B : ℝ≥0∞)
    (hwBound : ∀ᵐ y ∂ν, w y ≤ B)
    (hf : MemLp f 2 ((volume.restrict (Ioc (0 : ℝ) 1)).prod ν))
    (hd : MemLp d 2 ((volume.restrict (Ioc (0 : ℝ) 1)).prod ν))
    (hP : ∀ᵐ y ∂ν, (∫ x in (0 : ℝ)..1, ‖f (x, y)‖ ^ 2) ≤
      ‖∫ x in (0 : ℝ)..1, f (x, y)‖ ^ 2 +
        ((2 * Real.pi) ^ 2)⁻¹ * ∫ x in (0 : ℝ)..1, ‖d (x, y)‖ ^ 2)
    (hzero : ∀ᵐ y ∂ν, (∫ x in (0 : ℝ)..1, f (x, y)) = 0) :
    (∫⁻ p : ℝ × ℝ, w p.2 * ENNReal.ofReal (‖f p‖ ^ 2)
      ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod ν)) ≤
      (B * ENNReal.ofReal (((2 * Real.pi) ^ 2)⁻¹)) *
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (‖d p‖ ^ 2)
          ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod ν) := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
  let A (p : ℝ × ℝ) := ‖f p‖ ^ 2
  let D (p : ℝ × ℝ) := ‖d p‖ ^ 2
  let K : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let AK (y : ℝ) := ∫⁻ x, ENNReal.ofReal (A (x, y)) ∂μ
  let DK (y : ℝ) := ∫⁻ x, ENNReal.ofReal (D (x, y)) ∂μ
  have hFInt : Integrable A (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hDInt : Integrable D (μ.prod ν) :=
    (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd
  have hAm := hFInt.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hDm := hDInt.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  change (∫⁻ p : ℝ × ℝ, w p.2 * ENNReal.ofReal (A p) ∂μ.prod ν) ≤
    (B * ENNReal.ofReal K) * ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (D p) ∂μ.prod ν
  have hWA : AEMeasurable (fun p : ℝ × ℝ => w p.2 * ENNReal.ofReal (A p)) (μ.prod ν) :=
    (hw.comp measurable_snd).aemeasurable.mul hAm
  rw [lintegral_prod_symm _ hWA,
    lintegral_prod_symm _ hDm, ← lintegral_const_mul'' _ hDm.lintegral_prod_left']
  apply lintegral_mono_ae
  filter_upwards [hwBound, hP, hzero, hFInt.prod_left_ae, hDInt.prod_left_ae] with y hy hp hz hFy hDy
  simp only [hz, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
    intervalIntegral.integral_of_le zero_le_one] at hp
  change (∫ x, A (x, y) ∂μ) ≤ K * ∫ x, D (x, y) ∂μ at hp
  have hAE (v : ℝ → ℝ) (hv : Integrable v μ) (hvpos : ∀ x, 0 ≤ v x) :
      ENNReal.ofReal (∫ x, v x ∂μ) = ∫⁻ x, ENNReal.ofReal (v x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hv (Eventually.of_forall hvpos)
  have hAk := hAE _ hFy (fun x => sq_nonneg ‖f (x, y)‖)
  have hDk := hAE _ hDy (fun x => sq_nonneg ‖d (x, y)‖)
  have hp' := ENNReal.ofReal_le_ofReal hp
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ K), hAk, hDk] at hp'
  calc
    (∫⁻ x, w y * ENNReal.ofReal (A (x, y)) ∂μ) ≤ B * AK y := by
      calc
        _ ≤ ∫⁻ x, B * ENNReal.ofReal (A (x, y)) ∂μ :=
          lintegral_mono (fun _ => by gcongr)
        _ = _ := lintegral_const_mul'' _ (hFy.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    _ ≤ B * (ENNReal.ofReal K * DK y) := by gcongr
    _ = _ := by rw [mul_assoc]

end WP.V5.Stage1.CuspFourier
