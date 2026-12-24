import Papers.WP.Proof.Spectral.EisensteinCompleteness.ComplexCosetIntegral
import Papers.WP.Proof.Spectral.EisensteinCompleteness.CutoffSeries
import Papers.WP.Proof.Spectral.EisensteinCompleteness.PeripheralCosetEquiv
import Papers.WP.Proof.Spectral.EisensteinCompleteness.WidthOneIntegral
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialOutgoingTail
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.CuspCyclicDomain

/-! The original initial Eisenstein remainder is orthogonal to all
cuspidal classes. Its absolute coset sum is controlled by the same
remainder at the real part of the spectral parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

open Set Filter MeasureTheory InnerProductSpace
open scoped MatrixGroups UpperHalfPlane ENNReal InnerProductSpace ComplexConjugate Pointwise

namespace WP.V5.Stage1.EisensteinResidualClassical

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Local.CosetUnfolding WP.V5.Spectral.ActualTraceDeterministic
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open WP.V5.Stage1.RegularizedHeat.CuspAtlasCount

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ

theorem original_initial_remainder_cusp_orthogonal
    (hArea : μ univ ≠ ⊤) (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) (s : ℂ) (hs : 1 < s.re) {T : ℝ} (hT : C.height j < T)
    (v : ActualOperator.H Γ) (hv : v ∈ Cusps.cuspidalSubspace C)
    (hLp : MemLp (E j s - originalIncomingCuspWave Γ C j s T) 2 μ) :
    ⟪v, hLp.toLp (E j s - originalIncomingCuspWave Γ C j s T)⟫_ℂ = 0 := by
  let P := C.scaling j
  let H := Subgroup.zpowers (C.generator j)
  let D := OrbitSurface.fundamentalDomain Γ
  let S := horoballStrip 1 0
  let e : ℍ ≃ₜ ℍ := Homeomorph.smul P
  have hS : MeasurableSet S := measurableSet_horoballStrip _ _
  have ht : IsFundamentalDomain H (e '' S) volume := by
    have he : S = {z : ℍ | z.re ∈ Ico 0 1} := by
      ext z
      exact ⟨fun hz => hz.1, fun hz => ⟨hz, z.im_pos⟩⟩
    rw [he]
    exact cusp_full_period_fundamentalDomain P (C.generator j) (generator_inFrame Γ C j)
  let R (w : ℂ) := E j w - originalIncomingCuspWave Γ C j w T
  let k := initialRemainingCuspProfile s T
  let projection := OrbitSurface.projection Γ
  let F (z : ℍ) := conj (v (projection z)) * k ((P⁻¹ • z).im)
  have hFm : Measurable F :=
    (Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable v).measurable.comp
      (OrbitSurface.measurable_projection Γ))).mul
      ((measurable_initialRemainingCuspProfile s T).comp
        (UpperHalfPlane.continuous_im.comp (isometry_smul ℍ P⁻¹).continuous).measurable)
  have hInv (a : H) (z : ℍ) : F (a • z) = F z := by
    obtain ⟨m, hm⟩ := a.property
    have hEq : leftPeripheralCoset Γ C j (a : Γ) = leftPeripheralCoset Γ C j 1 :=
      (leftPeripheralCoset_eq_iff Γ C j _ _).mpr ⟨m, hm.symm.trans (mul_one _).symm⟩
    have hh := congrArg (fun q => cuspCosetHeight Γ C j q z) hEq
    rw [cuspCosetHeight_mk, cuspCosetHeight_mk] at hh
    simp only [Subgroup.coe_one, one_smul] at hh
    change conj (v (projection ((a : Γ) • z))) * k ((P⁻¹ • ((a : Γ) • z)).im) = F z
    rw [show projection ((a : Γ) • z) = projection z from OrbitSurface.projection_smul Γ _ _]
    change conj (v (projection z)) * k ((P⁻¹ • ((a : Γ) • z)).im) =
      conj (v (projection z)) * k ((P⁻¹ • z).im)
    exact congrArg (fun y : ℝ => conj (v (projection z)) * k y) hh
  let b := originalPeripheralCosetEquiv Γ C j
  have hTerm (q : Γ ⧸ H) (z : ℍ) :
      F (q.out⁻¹ • z) = conj (v (projection z)) * k (cuspCosetHeight Γ C j (b q) z) := by
    rw [show b q = leftPeripheralCoset Γ C j q.out⁻¹ from originalPeripheralCosetEquiv_apply Γ C j q,
      cuspCosetHeight_mk]
    exact congrArg (fun x : Q => conj (v x) * k ((P⁻¹ • (q.out⁻¹ • z)).im))
      (OrbitSurface.projection_smul Γ q.out⁻¹ z)
  have hAbs (z : ℍ) :
      HasSum (fun q : Γ ⧸ H => ‖F (q.out⁻¹ • z)‖)
        (‖v (projection z)‖ * (R (s.re : ℂ) (projection z)).re) := by
    have h := (b.hasSum_iff.mpr (initial_remaining_cusp_series_norm Γ C E hE j s hs T z)).mul_left
      ‖v (projection z)‖
    simpa only [hTerm, norm_mul, Complex.norm_conj, Function.comp_apply, H, k, R, projection, Pi.sub_apply] using h
  have hSigned (z : ℍ) : (∑' q : Γ ⧸ H, F (q.out⁻¹ • z)) =
      conj (v (projection z)) * R s (projection z) := by
    have h := (b.hasSum_iff.mpr (initial_remaining_cusp_series Γ C E hE j s hs T z)).mul_left
      (conj (v (projection z)))
    simpa only [hTerm, Function.comp_apply, H, k, R, projection, Pi.sub_apply] using h.tsum_eq
  have hSr : 1 < (s.re : ℂ).re := by simpa only [Complex.ofReal_re] using hs
  have hLr : MemLp (R (s.re : ℂ)) 2 μ :=
    initial_eisenstein_minus_incoming_memLp Γ C E hE hArea j (s.re : ℂ) hSr hT
  have hDom : Integrable (fun x => conj (v x) * R (s.re : ℂ) x) μ := by
    apply (L2.integrable_inner v (hLr.toLp (R (s.re : ℂ)))).congr
    filter_upwards [hLr.coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, hx, mul_comm]
  have hProj : MeasurePreserving projection (volume.restrict D) μ :=
    ⟨OrbitSurface.measurable_projection Γ, rfl⟩
  have hUp := hProj.integrable_comp_of_integrable hDom
  have hInt : IntegrableOn F (e '' S) volume := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    change (∫⁻ z in e '' S, ‖F z‖ₑ) < ⊤
    rw [← lintegral_tsum_coset_unfolding H (OrbitSurface.isFundamentalDomain Γ) ht _
      hFm.enorm (fun a z => congrArg enorm (hInv a z))]
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hUp.hasFiniteIntegral
    simp only [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hAbs z).summable, (hAbs z).tsum_eq]
    apply ENNReal.ofReal_le_ofReal
    simp only [Function.comp_apply, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (norm_nonneg _)
  have he₀ : MeasurePreserving e volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ P) volume
  have he : MeasurePreserving e (volume.restrict S) (volume.restrict (e '' S)) := by
    refine ⟨e.measurable, ?_⟩
    have h := e.measurableEmbedding.restrict_map (volume : Measure ℍ) (e '' S)
    rw [he₀.map_eq, Set.preimage_image_eq _ e.injective] at h
    exact h.symm
  have heEq (z : ℍ) : (F ∘ e) z = k z.im * conj (v (projection (P • z))) := by
    simp only [F, Function.comp_apply, e, Homeomorph.smul_apply, inv_smul_smul, mul_comm]
  have heInt : IntegrableOn (F ∘ e) S volume := he.integrable_comp_of_integrable hInt
  have hStrip := full_unit_strip_integral_zero_of_cuspidal Γ C j v hv k
    (measurable_initialRemainingCuspProfile s T)
    (heInt.congr_fun (fun z _ => heEq z) hS)
  have hIntegral : (∫ z in e '' S, F z) = 0 := by
    calc
      _ = ∫ z in S, (F ∘ e) z := by
        rw [← he.map_eq]
        exact integral_map he.measurable.aemeasurable (he.map_eq.symm ▸ hInt.aestronglyMeasurable)
      _ = ∫ z in S, k z.im * conj (v (projection (P • z))) :=
        setIntegral_congr_fun hS (fun z _ => heEq z)
      _ = 0 := hStrip
  have hUnfold := complex_integral_tsum_coset_unfolding H (OrbitSurface.isFundamentalDomain Γ) ht F hFm hInv hInt
  rw [L2.inner_def]
  calc
    _ = ∫ x, conj (v x) * R s x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hLp.coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, hx, R, mul_comm]
    _ = ∫ z in D, conj (v (projection z)) * R s (projection z) := by
      let g (x : Q) := conj (v x) * R s x
      have hg : AEStronglyMeasurable g μ :=
        (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)).mul hLp.aestronglyMeasurable
      exact (congrArg (fun ν : Measure Q => ∫ x, g x ∂ν) hProj.map_eq.symm).trans
        (integral_map hProj.measurable.aemeasurable (hProj.map_eq.symm ▸ hg))
    _ = ∫ z in D, ∑' q : Γ ⧸ H, F (q.out⁻¹ • z) :=
      setIntegral_congr_fun (OrbitSurface.measurable_fundamentalDomain Γ) (fun z _ => (hSigned z).symm)
    _ = 0 := hUnfold.2.trans hIntegral

end WP.V5.Stage1.EisensteinResidualClassical
