import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Finiteness.Cardinality

/-! Simultaneous finite bases on a principal neighbourhood for finitely many modules. -/

noncomputable section
set_option autoImplicit false

open TensorProduct

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

private theorem atPoint [Module.Finite R M] [Module.Projective R M] (p : PrimeSpectrum R) :
    ∃ r : R, r ∉ p.asIdeal ∧
      Module.Free (Localization.Away r) (Localization.Away r ⊗[R] M) := by
  let K := Localization.AtPrime p.asIdeal
  let f := TensorProduct.mk R K M 1
  have hp : p ∈ Module.freeLocus R M := by
    rw [Module.freeLocus_eq_univ]
    trivial
  let : Module.Free K (K ⊗[R] M) := (Module.mem_freeLocus_iff_tensor p K).1 hp
  let : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  obtain ⟨r, hr, hR, _⟩ :=
    Module.FinitePresentation.exists_free_localizedModule_powers p.asIdeal.primeCompl f K
  exact ⟨r, hr, Module.Free.of_equiv' hR
    (LocalizedModule.equivTensorProduct (Submonoid.powers r) M)⟩

private theorem preserveFree (r : R)
    [Module.Free (Localization.Away r) (Localization.Away r ⊗[R] M)]
    (T : Type) [CommRing T] [Algebra R T] (h : IsUnit (algebraMap R T r)) :
    Module.Free T (T ⊗[R] M) := by
  let L := Localization.Away r
  let : Algebra L T := (IsLocalization.Away.lift r h).toAlgebra
  let : IsScalarTower R L T :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq r h x).symm
  exact Module.Free.of_equiv (AlgebraTensorModule.cancelBaseChange R L T T M)

/-- One principal neighbourhood serves any finite list of finite projective modules,
and freeness persists through every specialization on this same open. -/
theorem exists_actualFiniteProjective_commonFree {ι : Type} [Finite ι]
    (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, Module.Finite R (V i)] [∀ i, Module.Projective R (V i)]
    (p : PrimeSpectrum R) :
    ∃ r : R, r ∉ p.asIdeal ∧
      ∀ (T : Type) [CommRing T] [Algebra R T], IsUnit (algebraMap R T r) →
        ∀ i, Module.Free T (T ⊗[R] V i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose r hr hfree using fun i => atPoint (M := V i) p
  let w := ∏ i, r i
  have hw : w ∉ p.asIdeal := by
    intro h
    obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hr i hi
  refine ⟨w, hw, ?_⟩
  intro T _ _ h i
  let : Module.Free (Localization.Away (r i)) (Localization.Away (r i) ⊗[R] V i) := hfree i
  obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem r (Finset.mem_univ i)
  have h' : IsUnit (algebraMap R T (r i) * algebraMap R T a) := by
    change IsUnit (algebraMap R T (∏ j, r j)) at h
    rw [ha, map_mul] at h
    exact h
  exact preserveFree (r i) T (isUnit_of_mul_isUnit_left h')

/-- On the selected affine principal open the bases can be indexed by finite ordinals. -/
theorem exists_actualFiniteProjective_commonBases {ι : Type} [Finite ι]
    (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, Module.Finite R (V i)] [∀ i, Module.Projective R (V i)]
    (p : PrimeSpectrum R) :
    ∃ r : R, r ∉ p.asIdeal ∧
      ∀ i, ∃ n : ℕ, Nonempty (Module.Basis (Fin n) (Localization.Away r)
        (Localization.Away r ⊗[R] V i)) := by
  obtain ⟨r, hr, h⟩ := exists_actualFiniteProjective_commonFree V p
  let L := Localization.Away r
  let K := Localization.AtPrime p.asIdeal
  have hsub : Submonoid.powers r ≤ p.asIdeal.primeCompl :=
    Submonoid.powers_le.mpr hr
  let j : L →+* K := IsLocalization.map (M := Submonoid.powers r) (T := p.asIdeal.primeCompl)
    K (RingHom.id R) hsub
  let : Nontrivial L := j.domain_nontrivial
  refine ⟨r, hr, ?_⟩
  intro i
  let : Module.Free L (L ⊗[R] V i) := h L (IsLocalization.Away.algebraMap_isUnit r) i
  let b := Module.Free.chooseBasis L (L ⊗[R] V i)
  let : Finite (Module.Free.ChooseBasisIndex L (L ⊗[R] V i)) := Module.Finite.finite_basis b
  let I := Module.Free.ChooseBasisIndex L (L ⊗[R] V i)
  let : Fintype I := Fintype.ofFinite I
  exact ⟨Fintype.card I, ⟨b.reindex (Fintype.equivFin I)⟩⟩

end WP.AlgebraicGeometry
