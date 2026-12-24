import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScalarSpectralEnergyMeasure
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The scalar measure read from the original diagonal resolvent uniquely
determines its original bounded spectral multiplier calculus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Set MeasureTheory Filter
open scoped CStarAlgebra InnerProductSpace Topology CompactlySupported

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Task2.CriticalMoving.CauchyJump

/-- The nonreal diagonal Stieltjes transform characterizes the finite
scalar spectral measure on the real energy line. -/
theorem scalar_energy_measure_eq_of_stieltjes
    (ν μ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (h : ∀ z : ℂ, z.im≠0 →
      (∫ x : ℝ, ((x:ℂ)-z)⁻¹ ∂ν)=(∫ x : ℝ, ((x:ℂ)-z)⁻¹ ∂μ)) :
    ν=μ := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  have hPhi := φ.hasCompactSupport.uniformContinuous_of_continuous φ.continuous
  have hP (ε : ℝ) (hε : 0<ε) (x : ℝ) :
      (∫ y,poissonDensity ε (x-y) ∂ν)=(∫ y,poissonDensity ε (x-y) ∂μ) := by
    have hp : ((x:ℂ)+Complex.I*(ε:ℂ)).im≠0 := by simp [Complex.add_im,Complex.mul_im,hε.ne']
    have hm : ((x:ℂ)-Complex.I*(ε:ℂ)).im≠0 := by simp [Complex.sub_im,Complex.mul_im,hε.ne']
    have hν := diagonal_energy_spectral_measure_jump_eq_poisson ν x ε hε
    rw [h _ hp,h _ hm,diagonal_energy_spectral_measure_jump_eq_poisson μ x ε hε] at hν
    have hNZ : (2:ℂ)*(Real.pi:ℂ)*Complex.I≠0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    exact Complex.ofReal_injective (mul_left_cancel₀ hNZ hν.symm)
  have hν := scalar_spectral_measure_poisson_inversion ν φ hPhi φ.hasCompactSupport
  have hμ := scalar_spectral_measure_poisson_inversion μ φ hPhi φ.hasCompactSupport
  have hEq : (fun ε : ℝ => ∫ x, φ x*(∫ y,poissonDensity ε (x-y) ∂μ)) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => ∫ x, φ x*(∫ y,poissonDensity ε (x-y) ∂ν)) := by
    filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))] with ε hε
    simp only [hP ε hε]
  exact tendsto_nhds_unique hν (hμ.congr' hEq)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- A diagonal continuous multiplier that vanishes at the infinite-energy
endpoint is the integral against the same original Stieltjes measure. -/
theorem diagonal_energy_spectral_multiplier_of_stieltjes
    (A : V→ₗ.[ℂ]V) (R : V→L[ℂ]V) (hR : IsSelfAdjoint R)
    (hShift : ∀ y : V, ∃ hy : R y∈A.domain, A ⟨R y,hy⟩+R y=y)
    (hRes : ∀ z : ℂ, z.im≠0 → IsResolventAt A z)
    (u : V) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ z : ℂ, z.im≠0 →
      ⟪u,partialResolvent A z u⟫_ℂ=∫ t : ℝ, ((t:ℂ)-z)⁻¹ ∂ν)
    (q : ℝ→ℝ) (hq : Measurable q) (f : C(spectrum ℝ R,ℝ))
    (hF : ∀ t : spectrum ℝ R, t.val≠0 → f t=q (realSpectralEnergy t))
    (hF₀ : ∀ t : spectrum ℝ R, t.val=0 → f t=0) :
    (⟪u,(cfcHom hR f) u⟫_ℂ).re = ∫ t,q t ∂ν := by
  obtain ⟨η,hη,_,hCFC⟩ := exists_scalar_spectral_measure R hR u
  let _ : IsFiniteMeasure η := hη
  have he := scalar_energy_measure_eq_of_stieltjes ν (measureInRealSpectralEnergy η) fun z hz =>
    (hν z hz).symm.trans (diagonal_energy_spectral_measure_of_original_shift A R hR hShift u η hCFC z hz (hRes z hz))
  have hP : MeasurableSet {t : spectrum ℝ R | t.val≠0} :=
    ((measurableSet_singleton (0:ℝ)).preimage measurable_subtype_coe).compl
  rw [he,←hCFC,measureInRealSpectralEnergy,integral_map
    (measurable_real_spectral_energy R).aemeasurable hq.aestronglyMeasurable,
    ←integral_indicator hP]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    by_cases ht : t.val=0
    · rw [indicator_of_notMem (show t∉{t : spectrum ℝ R | t.val≠0} from fun h => h ht)]
      exact hF₀ t ht
    · rw [indicator_of_mem (show t∈{t : spectrum ℝ R | t.val≠0} from ht)]
      exact hF t ht

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
