import Papers.WP.Proof.Geometry.ActualDomainWeakDensity.ActualInjectiveEnergyBudget

/-! A genuine injective upstairs cell accounts for the ENTIRE saturation of
that cell inside the original fundamental domain. This is exact integration
of an actual a.e. deck-invariant density, retaining all deck translates. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel

theorem actual_injective_lintegral_eq_saturated_FD (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (S : Set ℍ) (hS : MeasurableSet S) (hinj : InjOn (OrbitSurface.projection Gamma) S)
    (f : ℍ → ℝ≥0∞) (hf : AEMeasurable f volume)
    (hinvariant : ∀ gamma : Gamma, ∀ᵐ z ∂volume, f (gamma • z) = f z) :
    (∫⁻ z in S, f z) = ∫⁻ z in OrbitSurface.fundamentalDomain Gamma,
      (OrbitSurface.projection Gamma ⁻¹' (OrbitSurface.projection Gamma '' S)).indicator f z := by
  classical
  have h := (OrbitSurface.isFundamentalDomain Gamma).lintegral_eq_tsum'' (S.indicator f)
  rw [lintegral_indicator hS] at h
  have hmeas (gamma : Gamma) : AEMeasurable
      (fun z : ℍ => S.indicator f (gamma • z))
        (volume.restrict (OrbitSurface.fundamentalDomain Gamma)) :=
    ((hf.indicator hS).comp_quasiMeasurePreserving
      (OrbitSurface.measurePreserving_action Gamma gamma).quasiMeasurePreserving).restrict
  rw [← lintegral_tsum hmeas] at h
  rw [h]
  apply lintegral_congr_ae
  have hall : ∀ᵐ z ∂volume, ∀ gamma : Gamma, f (gamma • z) = f z :=
    ae_all_iff.mpr hinvariant
  filter_upwards [ae_restrict_of_ae hall] with z hz
  by_cases hex : ∃ gamma : Gamma, gamma • z ∈ S
  · obtain ⟨gamma, hgamma⟩ := hex
    have hSat : z ∈ OrbitSurface.projection Gamma ⁻¹' (OrbitSurface.projection Gamma '' S) :=
      ⟨gamma • z, hgamma, OrbitSurface.projection_smul Gamma gamma z⟩
    rw [indicator_of_mem hSat, tsum_eq_single gamma]
    · rw [indicator_of_mem hgamma, hz gamma]
    · intro delta hne
      apply indicator_of_notMem
      intro hdelta
      have he : delta • z = gamma • z := hinj hdelta hgamma
        ((OrbitSurface.projection_smul Gamma delta z).trans
          (OrbitSurface.projection_smul Gamma gamma z).symm)
      exact hne (IsCancelSMul.right_cancel delta gamma z he)
  · have hzero (gamma : Gamma) : S.indicator f (gamma • z) = 0 :=
      indicator_of_notMem (fun hm => hex ⟨gamma, hm⟩) f
    have hSat : z ∉ OrbitSurface.projection Gamma ⁻¹' (OrbitSurface.projection Gamma '' S) := by
      rintro ⟨x, hx, he⟩
      obtain ⟨gamma, hgamma⟩ := (OrbitSurface.projection_eq_iff Gamma z x).mp he.symm
      exact hex ⟨gamma, hgamma.symm ▸ hx⟩
    simp only [hzero, tsum_zero, indicator_of_notMem hSat]

end WP.V5.Stage1.FermiCollar
