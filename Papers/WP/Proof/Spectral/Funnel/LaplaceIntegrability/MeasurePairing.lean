import Papers.WP.Proof.Spectral.Funnel.LaplaceIntegrability.RealOrbital

/-! Extension of the actual compact Riesz pairing by OWN monotone cutoff
and genuine geometric dominated convergence. No Laplace identity or finite
Laplace mass is assumed as an interface field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FunnelLaplace
open MeasureTheory Set Real Filter
open WP.V5.Spectral.PositiveOrbital WP.V5.Spectral.OrientedFunnel
open scoped _root_.Topology CompactlySupported

theorem represented_measure_laplace (mu : Measure ℝ) [IsLocallyFiniteMeasure mu]
    (hmu : ∀phi : C_c(ℝ,ℝ),(∫x,phi x ∂mu)=orbitalPairing phi)
    (a : ℝ) (ha : 1 < a) :
    Integrable (realLaplace a) mu ∧
      (∫u,realLaplace a u ∂mu)=
        ∫s in Ioi 0,waistWeight s*physicalOrientedOrbital (realLaplace a) s := by
  have hi (n : ℕ) : Integrable (laplaceCutoff a n) mu :=
    (laplaceCutoff a n).continuous.integrable_of_hasCompactSupport (laplaceCutoff a n).hasCompactSupport
  have hM := lintegral_tendsto_of_tendsto_of_monotone
    (μ:=mu) (f:=fun n u => ENNReal.ofReal (laplaceCutoff a n u))
    (F:=fun u => ENNReal.ofReal (realLaplace a u))
    (fun n => (ENNReal.measurable_ofReal.comp (laplaceCutoff a n).continuous.measurable).aemeasurable)
    (Eventually.of_forall (fun u m n hmn => ENNReal.ofReal_le_ofReal (laplaceCutoff_monotone a u hmn)))
    (Eventually.of_forall (fun u => ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (laplaceCutoff_tendsto a u)))
  have he (n : ℕ) :
      (∫⁻u,ENNReal.ofReal (laplaceCutoff a n u) ∂mu)=
        ENNReal.ofReal (orbitalPairing (laplaceCutoff a n)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n)
      (Eventually.of_forall (laplaceCutoff_nonneg a n)),hmu]
  simp_rw [he] at hM
  have hR := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (orbital_pairing_cutoff_tendsto a ha)
  have heq := tendsto_nhds_unique hM hR
  have hnn : 0 ≤ᵐ[mu] realLaplace a := Eventually.of_forall (fun u => (exp_pos _).le)
  have hfinite : HasFiniteIntegral (realLaplace a) mu := by
    rw [hasFiniteIntegral_iff_ofReal hnn]
    rw [heq]
    exact ENNReal.ofReal_lt_top
  have hint : Integrable (realLaplace a) mu :=
    ⟨(show Continuous (realLaplace a) by unfold realLaplace; fun_prop).aestronglyMeasurable,hfinite⟩
  refine ⟨hint,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.1,heq]
  apply ENNReal.toReal_ofReal
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact mul_nonneg (waistWeight_nonneg hs.le)
    (physical_oriented_nonneg (realLaplace a) (fun _ => (exp_pos _).le) s)
end WP.V5.Spectral.FunnelLaplace
