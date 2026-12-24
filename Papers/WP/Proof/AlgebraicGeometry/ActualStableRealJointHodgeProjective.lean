import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeLocal
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.LocalProperties.Reduced

/-! Constant residue rank on reduced affine charts, under change of ground ring. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct
open TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (M : Type) [AddCommGroup M] [Module R M]

theorem fibre_base_change (q : PrimeSpectrum S) :
    Module.finrank q.asIdeal.ResidueField (q.asIdeal.ResidueField ⊗[S] (S ⊗[R] M)) =
      let p := q.comap (algebraMap R S)
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M) := by
  let p := q.comap (algebraMap R S)
  let k := p.asIdeal.ResidueField
  let l := q.asIdeal.ResidueField
  let F : k →ₐ[R] l := Ideal.ResidueField.mapₐ p.asIdeal q.asIdeal (Algebra.ofId R S) rfl
  let : Algebra k l := F.toAlgebra
  let : IsScalarTower R k l := IsScalarTower.of_algebraMap_eq fun x ↦ (F.commutes x).symm
  let e : l ⊗[S] (S ⊗[R] M) ≃ₗ[l] l ⊗[k] (k ⊗[R] M) :=
    AlgebraTensorModule.cancelBaseChange R S l l M ≪≫ₗ
      (AlgebraTensorModule.cancelBaseChange R k l l M).symm
  exact e.finrank_eq.trans Module.finrank_baseChange

variable [IsNoetherianRing R] [IsReduced R] [Module.Finite R M]

theorem projective (g : ℕ)
    (h : ∀ p : PrimeSpectrum R,
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M) = g) :
    Module.Projective R M := by
  let _ := Module.finitePresentation_of_finite R M
  apply Module.freeLocus_eq_univ_iff.mp
  apply Set.eq_univ_iff_forall.mpr
  intro p
  let A := Localization.AtPrime p.asIdeal
  apply (Module.mem_freeLocus_iff_tensor p A).mpr
  apply local_free _ g
  intro q
  exact (fibre_base_change M q).trans (h _)

end WP.AlgebraicGeometry.MarkedCurves.Hodge
