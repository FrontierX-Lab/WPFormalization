import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelSpectralBottom
import Papers.WP.Proof.Spectral.Hecke.Profile.HeckeScalarBasics

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.FunnelSmoothFamily
open Set WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.HeckeProfileProof

/-- Continuity of the literal Hecke-exponent expression, including zero as
an ordinary scalar endpoint. No actual model at waist0 is asserted. -/
theorem literal_modelEnergy_continuous : Continuous modelEnergy := by
  have hw : Continuous (fun s : ℝ => 2*Real.cosh (s/4)) := by fun_prop
  have hd : Continuous (fun s : ℝ => heckeExponent (2*Real.cosh (s/4))) :=
    heckeExponent_continuousOn.comp_continuous hw (fun s => by
      change 2≤2*Real.cosh (s/4)
      linarith [Real.one_le_cosh (s/4)])
  exact hd.mul (continuous_const.sub hd)

/-- The SAME actual operator bottom is continuous on positive physical
waists, by its already-proved identification, not an arbitrary beta field. -/
theorem actual_funnel_energy_continuous (F : ActualFunnelFamily) :
    Continuous (actualFunnelEnergy F) := by
  have h : Continuous (fun s : Waist => modelEnergy s.val) :=
    literal_modelEnergy_continuous.comp continuous_subtype_val
  apply h.congr
  intro s
  exact (actual_funnel_spectral_bottom F s).symm

/-- Positive compact parameter sets have a genuine positive lower bound
for the TRUE actual ground energy. Compactness never includes waist0. -/
theorem actual_funnel_energy_positive_compact_floor (F : ActualFunnelFamily)
    (K : Set Waist) (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ m : ℝ, 0 < m ∧ ∀ s ∈ K, m ≤ actualFunnelEnergy F s := by
  obtain ⟨s,hs,hmin⟩ := hK.exists_isMinOn hne (actual_funnel_energy_continuous F).continuousOn
  exact ⟨actualFunnelEnergy F s,(actual_funnel_energy_bounds F s).1,hmin⟩

end WP.V5.Stage1.FunnelSmoothFamily
