import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! A point that becomes unramified after base change is already
unramified on the original scheme. This applies even to non-flat fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Openness

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra A B]

theorem tensorNull (M : Type) [AddCommGroup M] [Module A M]
    [Subsingleton (B ⊗[A] M)] (k l : Type) [Field k] [Field l] [Algebra A k]
    [Algebra A l] [Algebra B k] [Algebra l k] [IsScalarTower A l k] [IsScalarTower A B k] :
    Subsingleton (l ⊗[A] M) := by
  have h : Subsingleton (k ⊗[A] M) :=
    (AlgebraTensorModule.cancelBaseChange A B k k M).subsingleton_congr.mp inferInstance
  have h' : Subsingleton (k ⊗[l] (l ⊗[A] M)) :=
    (AlgebraTensorModule.cancelBaseChange A l k k M).subsingleton_congr.mpr h
  exact (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right l k).mp h'

theorem support (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Subsingleton (B ⊗[A] M)] (q : PrimeSpectrum B) :
    PrimeSpectrum.comap (algebraMap A B) q ∉ Module.support A M := by
  let p := PrimeSpectrum.comap (algebraMap A B) q
  let k := q.asIdeal.ResidueField
  let l := p.asIdeal.ResidueField
  let _ : Algebra A k := ((algebraMap B k).comp (algebraMap A B)).toAlgebra
  let _ : IsScalarTower A B k := .of_algebraMap_eq' rfl
  let _ : Algebra l k := (Ideal.ResidueField.map p.asIdeal q.asIdeal (algebraMap A B) rfl).toAlgebra
  let _ : IsScalarTower A l k := .of_algebraMap_eq fun a =>
    (Ideal.ResidueField.map_algebraMap p.asIdeal q.asIdeal (algebraMap A B) rfl a).symm
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
  exact tensorNull (B := B) M k l

theorem unramified [Algebra R A] [Algebra R S] [Algebra S B] [Algebra R B]
    [IsScalarTower R S B] [IsScalarTower R A B] [Algebra.IsPushout R S A B]
    [Algebra.FiniteType R A] [Algebra.FormallyUnramified S B] (q : PrimeSpectrum B) :
    PrimeSpectrum.comap (algebraMap A B) q ∈ Algebra.unramifiedLocus R A := by
  rw [Algebra.unramifiedLocus_eq_compl_support, Set.mem_compl_iff]
  have : Subsingleton (B ⊗[A] Ω[A⁄R]) :=
    (KaehlerDifferential.tensorKaehlerEquiv R S A B).subsingleton_congr.mpr
      ((Algebra.formallyUnramified_iff S B).mp inferInstance)
  exact support _ q

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Openness
