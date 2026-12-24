import Papers.WP.Proof.Spectral.CriticalMatching.Complement.ReducingSelfAdjoint

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.CriticalComplement
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving.PartialSpectral
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (A : H →ₗ.[ℂ] H) (V : Submodule ℂ H) [CompleteSpace V]
variable (hp : ∀ x : A.domain, V.starProjection x ∈ A.domain)
variable (hc : ∀ x : A.domain, A ⟨V.starProjection x,hp x⟩ = V.starProjection (A x))
include hp hc

theorem reducing_resolvent_restrict (z : ℂ) (hz : IsResolventAt A z) :
    IsResolventAt (part A V) z := by
  obtain ⟨R,hRight,hLeft⟩ := hz
  have hRV : ∀ y : V, R (y : H) ∈ V := by
    intro y
    obtain ⟨hRy,hy⟩ := hRight y
    have he : A ⟨V.starProjection (R y),hp ⟨R y,hRy⟩⟩ - z • V.starProjection (R y) = y := by
      rw [hc ⟨R y,hRy⟩,←map_smul,←map_sub,hy,V.starProjection_eq_self_iff.mpr y.property]
    have hh := hLeft ⟨V.starProjection (R y),hp ⟨R y,hRy⟩⟩
    rw [he] at hh
    rw [hh]
    exact V.starProjection_apply_mem _
  let RV : V →L[ℂ] V := (R.domRestrict V).codRestrict V hRV
  refine ⟨RV,?_,?_⟩
  · intro y
    obtain ⟨hRy,hy⟩ := hRight y
    have hAy : A ⟨R y,hRy⟩ ∈ V := by
      have he : A ⟨R y,hRy⟩ = (y : H) + z • R y := sub_eq_iff_eq_add.mp hy
      rw [he]
      exact V.add_mem y.property (V.smul_mem z (hRV y))
    have hRVdom : RV y ∈ (part A V).domain :=
      (part_domain_iff A V (RV y)).mpr ⟨hRy,hAy⟩
    refine ⟨hRVdom,?_⟩
    apply Subtype.ext
    change ((part A V) ⟨RV y,hRVdom⟩ : H) - z • R y = (y : H)
    rw [part_apply_coe A V]
    exact hy
  · intro x
    apply Subtype.ext
    change R (((part A V) x : H)-z • ((x : V) : H)) = ((x : V) : H)
    rw [part_apply_coe A V]
    exact hLeft ⟨((x : V) : H),part_domain_mem_ambient A V x⟩

theorem reducing_complexSpectrum_subset : complexSpectrum (part A V) ⊆ complexSpectrum A := by
  intro z hz
  change ¬IsResolventAt A z
  intro hr
  exact hz (reducing_resolvent_restrict A V hp hc z hr)

theorem reducing_realSpectrum_subset : realSpectrum (part A V) ⊆ realSpectrum A :=
  fun _ h => reducing_complexSpectrum_subset A V hp hc h

end WP.V5.Stage1.CriticalComplement
