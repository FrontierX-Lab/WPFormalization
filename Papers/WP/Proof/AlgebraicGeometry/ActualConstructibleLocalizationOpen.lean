import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteCoefficientConstructibleCover

/-! Constructible tests on all primes of a local ring hold on a Zariski neighbourhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TopologicalSpace
open Topology

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog


theorem constructible_neighbourhood {R : Type} [CommRing R] (p : PrimeSpectrum R)
    (C : Set (PrimeSpectrum R)) (hC : IsConstructible C)
    (h : ∀ x, PrimeSpectrum.comap (algebraMap R (Localization.AtPrime p.asIdeal)) x ∈ C) :
    ∃ V : Set (PrimeSpectrum R), IsOpen V ∧ p ∈ V ∧ V ⊆ C := by
  classical
  let M := p.asIdeal.primeCompl
  let W (a : M) : Set (PrimeSpectrum R) := C ∪ (PrimeSpectrum.basicOpen a.val : Set _)ᶜ
  have hw (a : M) : IsConstructible (W a) :=
    hC.union (isConstructible_compl.mpr PrimeSpectrum.isConstructible_basicOpen)
  have hc (x : PrimeSpectrum R) : ∃ a, PrimeSpectrum.comap (RingHom.id R) x ∈ W a := by
    change ∃ a, x ∈ W a
    by_cases hh : Disjoint (M : Set R) (x.asIdeal : Set R)
    · have hx : x ∈ Set.range (PrimeSpectrum.comap
          (algebraMap R (Localization.AtPrime p.asIdeal))) := by
        rw [PrimeSpectrum.localization_comap_range (Localization.AtPrime p.asIdeal) M]
        exact hh
      obtain ⟨y, rfl⟩ := hx
      exact ⟨1, Or.inl (h y)⟩
    obtain ⟨a, ha, ha'⟩ := Set.not_disjoint_iff.mp hh
    exact ⟨⟨a, ha⟩, Or.inr (fun ha₀ => ha₀ ha')⟩
  obtain ⟨s, hs⟩ := exists_finset_constructibleImageCover (RingHom.id R) W hw hc
  let U := ⋂ a ∈ s, (PrimeSpectrum.basicOpen a.val : Set (PrimeSpectrum R))
  refine ⟨U, isOpen_biInter_finset fun a _ => (PrimeSpectrum.basicOpen a.val).isOpen,
    Set.mem_iInter₂.mpr fun a _ => a.property, ?_⟩
  intro x hx
  obtain ⟨a, ha, hax⟩ := hs x
  exact hax.resolve_right (fun he => he (Set.mem_iInter₂.mp hx a ha))

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
