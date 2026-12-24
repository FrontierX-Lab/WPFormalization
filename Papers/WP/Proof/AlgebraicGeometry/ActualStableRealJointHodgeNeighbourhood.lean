import Mathlib.RingTheory.Flat.LocallyFree

/-! Trivialize a finite projective module on a principal neighbourhood of the specified point. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

variable {R : Type} [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

theorem neighbourhood (g : ℕ)
    (h : ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = g) (p : PrimeSpectrum R) :
    ∃ a ∉ p.asIdeal, Nonempty
      (Module.Basis (Fin g) (Localization.Away a) (Localization.Away a ⊗[R] M)) := by
  obtain ⟨a,ha,hfree⟩ :=
    Module.Free.away_of_finite_of_flat_of_rankAtStalk_constant M p.asIdeal
      (fun _ _ => (h _).trans (h _).symm)
  let A := Localization.Away a
  let e : LocalizedModule.Away a M ≃ₗ[A] A ⊗[R] M :=
    LocalizedModule.equivTensorProduct (Submonoid.powers a) M
  let _ : Module.Free A (A ⊗[R] M) := Module.Free.of_equiv e
  have hp : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R A)) := by
    rw [PrimeSpectrum.localization_away_comap_range A a]
    exact ha
  obtain ⟨q, hq⟩ := hp
  let _ : Nontrivial A := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨q⟩
  have hr : Module.rankAtStalk (A ⊗[R] M) q = g := by
    rw [Module.rankAtStalk_baseChange, hq, h]
  rw [Module.rankAtStalk_eq_finrank_of_free] at hr
  exact ⟨a,ha,⟨Module.finBasisOfFinrankEq A _ hr⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.Hodge
