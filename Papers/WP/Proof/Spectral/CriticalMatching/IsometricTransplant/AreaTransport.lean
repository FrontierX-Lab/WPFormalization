import Papers.WP.Proof.Spectral.CriticalMatching.LocalTrialTransport.CompactTransport
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.IsometricTransplant
open Set MeasureTheory
open WP.V5.Stage1.LocalTrialTransport

/-- Exact integral transport through an actual open-set area-preserving
homeomorphism, extended by zero. This is a normal geometric measure premise,
not an assumed integral, spectral observation or error conclusion. -/
theorem integral_zero_extended_transport
    {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [T2Space X] [T2Space Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set X} {V : Set Y} (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ₜ V)
    (μ : Measure X) (ν : Measure Y)
    (hMP : MeasurePreserving e (μ.comap Subtype.val) (ν.comap Subtype.val))
    (u : X → ℂ) (hu : ∀ x∉U,u x=0) (F : ℂ → E) (hF : F 0=0) :
    (∫ y,F (transport e (fun x : U => u x.val) y) ∂ν) = ∫ x,F (u x) ∂μ := by
  have ht : ∀ y∉V,F (transport e (fun x : U => u x.val) y)=0 := by
    intro y hy
    rw [transport_off e _ hy,hF]
  have hs : ∀ x∉U,F (u x)=0 := by intro x hx;rw [hu x hx,hF]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero ht,
    ←setIntegral_eq_integral_of_forall_compl_eq_zero hs,
    ←integral_subtype_comap hV.measurableSet,
    ←integral_subtype_comap hU.measurableSet]
  have hp := hMP.integral_comp (e.measurableEmbedding) (fun y : V => F (transport e (fun x : U => u x.val) y.val))
  rw [←hp]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [transport_on]
  simp only [Homeomorph.symm_apply_apply]

end WP.V5.Stage1.IsometricTransplant
