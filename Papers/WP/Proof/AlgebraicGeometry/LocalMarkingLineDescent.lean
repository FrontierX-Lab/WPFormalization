import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.LinearAlgebra.Finsupp.Pi

/-! Faithfully flat local detection and affine spreading of an actual marking line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R S M : Type} [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]

private def moduleLineOfFinrank [Nontrivial R] [Module.Free R M] (h : Module.finrank R M = 1) :
    M ≃ₗ[R] R :=
  (Module.basisUnique Unit h).repr ≪≫ₗ Finsupp.uniqueLinearEquiv R R Unit.unit

/-- A finite marking module which becomes a line over a faithfully flat local
algebra is already a line over the original local ring. -/
def localMarkingLineOfFaithfullyFlat [IsLocalRing R] [Nontrivial S] [Algebra R S]
    [Module.FaithfullyFlat R S] [Module.Finite R M]
    (e : S ⊗[R] M ≃ₗ[S] S) : M ≃ₗ[R] R := by
  let : Module.Free S (S ⊗[R] M) := Module.Free.of_equiv e.symm
  let : Module.Flat R M := Module.Flat.of_flat_tensorProduct R M S
  let : Module.Free R M := Module.free_of_flat_of_isLocalRing
  have h := e.finrank_eq
  rw [Module.finrank_baseChange, Module.finrank_self] at h
  exact moduleLineOfFinrank h

/-- A marking module that is a line at a prime is a line on an actual principal
neighbourhood of that prime. -/
theorem localizedMarkingLine_spreads [Module.FinitePresentation R M] (p : PrimeSpectrum R)
    (e : LocalizedModule p.asIdeal.primeCompl M ≃ₗ[Localization.AtPrime p.asIdeal]
      Localization.AtPrime p.asIdeal) :
    ∃ r : R, r ∉ p.asIdeal ∧
      Nonempty (LocalizedModule.Away r M ≃ₗ[Localization.Away r] Localization.Away r) := by
  let : Module.Free (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M) :=
    Module.Free.of_equiv e.symm
  obtain ⟨r, hr, hFree, hRank⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M) (Localization.AtPrime p.asIdeal)
  have hNontrivial : Nontrivial (Localization.Away r) :=
    (show Localization.Away r →+* Localization.AtPrime p.asIdeal from IsLocalization.map
      (M := Submonoid.powers r) (T := p.asIdeal.primeCompl) _
      (RingHom.id _) (Submonoid.powers_le.mpr hr)).domain_nontrivial
  have h := hRank.trans e.finrank_eq
  rw [Module.finrank_self] at h
  exact ⟨r, hr, ⟨moduleLineOfFinrank h⟩⟩

end WP.AlgebraicGeometry
