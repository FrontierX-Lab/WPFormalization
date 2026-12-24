import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! The relative dimension of the same actual smooth chart is detected
by its Kähler module at any original point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Algebra AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

/-- A local standard-smooth dimension gives the dimension of the actual
residue-space of Kähler differentials at the original affine point. -/
theorem actualAffineSmoothDimension_residueRank
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (n : ℕ) (p : PrimeSpectrum A)
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n) (algebraMap R A)) :
    Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] Ω[A⁄R]) = n := by
  obtain ⟨S, hS, hStd⟩ := h
  have hPoint : ∃ s ∈ S, s ∉ p.asIdeal := by
    by_contra! hn
    exact p.isPrime.ne_top (top_unique (hS ▸ Ideal.span_le.mpr hn))
  obtain ⟨s, hs, hp⟩ := hPoint
  let K := p.asIdeal.ResidueField
  let U := Localization.Away s
  have hnz : algebraMap A K s ≠ 0 := by
    intro hzero
    apply hp
    have hker : s ∈ RingHom.ker (algebraMap A K) := hzero
    rwa [p.asIdeal.ker_algebraMap_residueField] at hker
  let τ : U →ₐ[A] K := IsLocalization.Away.liftAlgHom (f := Algebra.ofId A K) s
    (isUnit_iff_ne_zero.mpr hnz)
  let : Algebra U K := τ.toRingHom.toAlgebra
  let : IsScalarTower A U K := IsScalarTower.of_algebraMap_eq fun x => (τ.commutes x).symm
  let : Nontrivial U := (algebraMap U K).domain_nontrivial
  let : Algebra.IsStandardSmoothOfRelativeDimension n R U :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mp (by
      rw [IsScalarTower.algebraMap_eq R A U]
      exact hStd s hs)
  let : Algebra.IsStandardSmooth R U := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n
  let : Algebra.FormallyEtale A U := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers s)
  let : Module.Free U Ω[U⁄R] := Algebra.IsStandardSmooth.free_kaehlerDifferential
  let b := Module.Free.chooseBasis U Ω[U⁄R]
  let κ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A U
  let e := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) κ.symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.cancelBaseChange A U K K Ω[A⁄R]
  rw [Module.finrank_eq_nat_card_basis ((b.baseChange K).map e), ← Module.finrank_eq_nat_card_basis b]
  exact Module.finrank_eq_of_rank_eq (Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential n)

/-- On an actual nonempty affine-base smooth chart, two claimed relative
dimensions must be equal. -/
theorem actualSmoothRelativeDimension_eq_of_point {R : CommRingCat.{0}} {Y : Scheme.{0}}
    (p : Y ⟶ Spec R) (x : Y) (m n : ℕ)
    [SmoothOfRelativeDimension m p] [SmoothOfRelativeDimension n p] : m = n := by
  obtain ⟨A, j, hj, z, _⟩ := Scheme.exists_Spec_apply_eq x
  let : IsOpenImmersion j := hj
  let f := Spec.preimage (j ≫ p)
  let : Algebra R A := f.hom.toAlgebra
  have hf : Spec.map f = j ≫ p := Spec.map_preimage _
  have hm : SmoothOfRelativeDimension m (Spec.map f) := by
    rw [hf, ← zero_add m]
    infer_instance
  have hn : SmoothOfRelativeDimension n (Spec.map f) := by
    rw [hf, ← zero_add n]
    infer_instance
  have hm' := (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension m)).mp hm
  have hn' := (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)).mp hn
  exact (actualAffineSmoothDimension_residueRank m z hm').symm.trans
    (actualAffineSmoothDimension_residueRank n z hn')

end WP.AlgebraicGeometry
