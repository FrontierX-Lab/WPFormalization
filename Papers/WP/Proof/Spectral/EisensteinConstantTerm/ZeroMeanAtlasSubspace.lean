import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspZeroForm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! The vanishing constant modes above a fixed original width-one height
define a closed complex subspace of the same physical quotient L². -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Filter MeasureTheory Set InnerProductSpace
open scoped MatrixGroups UpperHalfPlane ENNReal Topology ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.CuspFourier WP.V5.Stage1.DenseCuspZero

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)

/-- Pairing with the indicator of a finite embedded physical annulus is a
bounded observation in the original finite-area quotient Hilbert space. -/
def originalAnnulusObservation (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    (j : Fin C.count) (a H : ℝ) (hDeep : 1/(2*Real.sinh (1/4)) < a) :
    ActualOperator.H Γ →L[ℂ] ℂ :=
  let μ := ActualPDE.surfaceArea Γ
  let B := physicalCuspAnnulus Γ (C.scaling j) a H
  letI : IsFiniteMeasure μ := ⟨hArea.lt_top⟩
  let hB : MeasurableSet B := (physical_annulus_measure_dictionary Γ (C.generator j)
    (atlas_generator_primitive Γ C j) (C.scaling j) (atlas_generator_signed_frame Γ C j) a H hDeep).1
  let w : ActualPDE.Surface Γ → ℂ := B.indicator (fun _ => 1)
  let hw : MemLp w 2 μ := (memLp_const 1).indicator hB
  innerSL ℂ (hw.toLp w)

theorem original_annulus_observation_eq
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    (j : Fin C.count) (a H : ℝ) (hDeep : 1/(2*Real.sinh (1/4)) < a)
    (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)) :
    originalAnnulusObservation Γ C hArea j a H hDeep (hf.toLp f) =
      ∫ x in physicalCuspAnnulus Γ (C.scaling j) a H,f x ∂ActualPDE.surfaceArea Γ := by
  let B := physicalCuspAnnulus Γ (C.scaling j) a H
  have hB : MeasurableSet B := (physical_annulus_measure_dictionary Γ (C.generator j)
    (atlas_generator_primitive Γ C j) (C.scaling j) (atlas_generator_signed_frame Γ C j) a H hDeep).1
  have : IsFiniteMeasure (ActualPDE.surfaceArea Γ) := ⟨hArea.lt_top⟩
  let w : ActualPDE.Surface Γ → ℂ := B.indicator (fun _ => 1)
  have hw : MemLp w 2 (ActualPDE.surfaceArea Γ) := (memLp_const 1).indicator hB
  change inner ℂ (hw.toLp w) (hf.toLp f) = _
  rw [MeasureTheory.L2.inner_def,←integral_indicator hB]
  apply integral_congr_ae
  filter_upwards [hw.coeFn_toLp,hf.coeFn_toLp] with x hx hy
  rw [hx,hy,RCLike.inner_apply]
  by_cases he : x∈B <;> simp [w,he]

/-- Vanishing of all native physical annulus observations encodes a closed
zero-constant-mode subspace of the original quotient. -/
def originalZeroMeanAtlasSubspace (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    (a : ℝ) (hDeep : 1/(2*Real.sinh (1/4)) < a) : Submodule ℂ (ActualOperator.H Γ) :=
  ⨅ (j : Fin C.count) (H : ℝ), (originalAnnulusObservation Γ C hArea j a H hDeep).ker

theorem original_zero_mean_atlas_subspace_isClosed (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    (a : ℝ) (hDeep : 1/(2*Real.sinh (1/4)) < a) :
    IsClosed (originalZeroMeanAtlasSubspace Γ C hArea a hDeep : Set (ActualOperator.H Γ)) := by
  simp only [originalZeroMeanAtlasSubspace,Submodule.coe_iInf]
  exact isClosed_iInter fun j => isClosed_iInter fun H =>
    (originalAnnulusObservation Γ C hArea j a H hDeep).isClosed_ker

private theorem weighted_original_mean_integral
    (j : Fin C.count) (a H : ℝ) (hDeep : 1/(2*Real.sinh (1/4)) < a)
    (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)) :
    let m (y : ℝ) := ((1/y^2 : ℝ) : ℂ)*∫ x,Cusps.pullback C f j x y ∂Cusps.horocycleMeasure
    IntegrableOn m (Icc a H) ∧ (∫ y in Icc a H,m y) =
      ∫ x in physicalCuspAnnulus Γ (C.scaling j) a H,f x ∂ActualPDE.surfaceArea Γ := by
  obtain ⟨hI,hEq⟩ := actual_annulus_fourier_integral Γ C j a H hDeep f hf
  rw [integral_prod_symm _ hI] at hEq
  have hm := hI.integral_prod_right
  simp_rw [integral_const_mul,restrict_Ico_eq_restrict_Icc] at hEq hm
  exact ⟨hm,hEq.symm⟩

/-- The actual closed subspace is exactly the original almost-everywhere
physical zero Fourier condition above the prescribed height. -/
theorem mem_original_zero_mean_atlas_subspace_iff
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤) (b : ℝ)
    (hDeep : 1/(2*Real.sinh (1/4)) < b⁻¹)
    (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 (ActualPDE.surfaceArea Γ)) :
    hf.toLp f ∈ originalZeroMeanAtlasSubspace Γ C hArea b⁻¹ hDeep ↔ HasZeroTailMeans C b f := by
  let a := b⁻¹
  have hA : 0<a := (by positivity : 0 < 1/(2*Real.sinh (1/4))).trans hDeep
  change hf.toLp f ∈ originalZeroMeanAtlasSubspace Γ C hArea a hDeep ↔ _
  rw [hasZeroTailMeans_iff C b hDeep hf]
  simp only [originalZeroMeanAtlasSubspace,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe,
    original_annulus_observation_eq]
  constructor
  · intro h j
    let m (y : ℝ) := ((1/y^2 : ℝ) : ℂ)*∫ x,Cusps.pullback C f j x y ∂Cusps.horocycleMeasure
    have hI (H : ℝ) : IntegrableOn m (Icc a H) :=
      (weighted_original_mean_integral Γ C j a H hDeep f hf).1
    have hNull (H : ℝ) (hH : a<H) : (∫ y in a..H,m y) = 0 := by
      rw [intervalIntegral.integral_of_le hH.le,restrict_Ioc_eq_restrict_Icc]
      exact (weighted_original_mean_integral Γ C j a H hDeep f hf).2.trans (h j H)
    have hLoc (n : ℕ) : ∀ᵐ y : ℝ, y∈ Icc a (a+n) →
        HasDerivAt (fun H => ∫ z in a..H,m z) (m y) y := by
      have hAn : a≤a+(n:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
      have hInt : IntervalIntegrable m volume a (a+n) := by
        apply intervalIntegrable_iff_integrableOn_Icc_of_le hAn |>.mpr
        exact hI _
      filter_upwards [hInt.ae_hasDerivAt_integral] with y hy hYn
      exact hy (by rwa [uIcc_of_le hAn]) a (by rw [uIcc_of_le hAn]; exact ⟨le_rfl,hAn⟩)
    change ∀ᵐ y ∂(volume : Measure ℝ).restrict (Ici a),
      (∫ x,Cusps.pullback C f j x y ∂Cusps.horocycleMeasure)=0
    rw [←restrict_Ioi_eq_restrict_Ici]
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [ae_all_iff.mpr hLoc] with y hy hY
    obtain ⟨n,hn⟩ := exists_nat_ge (y-a)
    have hd := hy n ⟨hY.le,by linarith⟩
    have hP : (fun H => ∫ z in a..H,m z) =ᶠ[𝓝 y] (fun _ => (0:ℂ)) :=
      Filter.Eventually.mono (Ioi_mem_nhds hY) fun H hH => hNull H hH
    have hz := hd.unique ((hasDerivAt_const y (0:ℂ)).congr_of_eventuallyEq hP)
    have hW : ((1/y^2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (one_div_ne_zero (pow_ne_zero _ (hA.trans hY).ne'))
    exact (mul_eq_zero.mp hz).resolve_left hW
  · intro h j H
    rw [←(weighted_original_mean_integral Γ C j a H hDeep f hf).2]
    apply integral_eq_zero_of_ae
    have hRestr : (volume : Measure ℝ).restrict (Icc a H) ≤ volume.restrict (Ici b⁻¹) :=
      Measure.restrict_mono (fun _ hY => hY.1) le_rfl
    filter_upwards [(h j).filter_mono (ae_mono hRestr)] with y hy
    rw [hy,mul_zero]
    rfl

#print axioms original_annulus_observation_eq
#print axioms original_zero_mean_atlas_subspace_isClosed
#print axioms mem_original_zero_mean_atlas_subspace_iff

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
