import Papers.WP.Proof.Geometry.HyperbolicMeasure

/-! An original a.e. deck-invariant nonnegative density has at most its
fundamental-domain energy on any injective actual piece. The whole countable
unfolding is retained; there is no finite-translates or chosen-selector bound. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel

theorem actual_injective_lintegral_le_fundamentalDomain (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (S : Set ℍ) (hS : MeasurableSet S) (hinj : InjOn (OrbitSurface.projection Gamma) S)
    (f : ℍ → ℝ≥0∞) (hf : AEMeasurable f volume)
    (hinvariant : ∀ gamma : Gamma, ∀ᵐ z ∂volume, f (gamma • z) = f z) :
    (∫⁻ z in S, f z) ≤ ∫⁻ z in OrbitSurface.fundamentalDomain Gamma, f z := by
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
  apply lintegral_mono_ae
  have hall : ∀ᵐ z ∂volume, ∀ gamma : Gamma, f (gamma • z) = f z :=
    ae_all_iff.mpr hinvariant
  filter_upwards [ae_restrict_of_ae hall] with z hz
  by_cases hex : ∃ gamma : Gamma, gamma • z ∈ S
  · obtain ⟨gamma, hgamma⟩ := hex
    rw [tsum_eq_single gamma]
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
    simp only [hzero, tsum_zero, zero_le]

end WP.V5.Stage1.FermiCollar
