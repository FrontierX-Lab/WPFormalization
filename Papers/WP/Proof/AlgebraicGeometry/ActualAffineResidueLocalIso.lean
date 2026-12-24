import Papers.WP.Proof.AlgebraicGeometry.ActualAffineResidueLocalization
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineResidueLocalizationBaseChange
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! Literal relative affine maps that are isomorphisms on one residue fibre
are isomorphisms on principal neighbourhoods along that fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct

namespace WP.AlgebraicGeometry

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

private theorem affineAlgebra_lTensor_apply {K : Type} [CommRing K] [Algebra R K]
    (x : K ⊗[R] A) :
    ((Algebra.linearMap A B).restrictScalars R).lTensor K x =
      Algebra.TensorProduct.map (AlgHom.id R K) (IsScalarTower.toAlgHom R A B) x := by
  induction x using TensorProduct.inductionOn with
  | tmul x a => rfl
  | add x y hx hy => simp only [map_add,hx,hy]

set_option maxHeartbeats 1100000 in
-- The construction retains the original towers on both nested principal restrictions.
/-- A genuine affine map with finite presentation and flat original source is an isomorphism on
nested principal opens around each point where the original base residue map is an isomorphism. -/
theorem affineAlgebra_exists_nested_away_bijective_of_relativeFibre
    [Module.FinitePresentation A B] [Module.Flat R B] (q : PrimeSpectrum A)
    (h : Function.Bijective (Algebra.TensorProduct.map (AlgHom.id R
      (q.comap (algebraMap R A)).asIdeal.ResidueField) (IsScalarTower.toAlgHom R A B))) :
    ∃ a : A, a ∉ q.asIdeal ∧
      ∃ p : PrimeSpectrum (Localization.Away a), p.comap (algebraMap A (Localization.Away a)) = q ∧
      ∃ b : Localization.Away a, b ∉ p.asIdeal ∧ Function.Bijective
        (Localization.awayMap (Localization.awayMap (algebraMap A B) a) b) := by
  let k := (q.comap (algebraMap R A)).asIdeal.ResidueField
  have hf : Function.Surjective (((Algebra.linearMap A B).restrictScalars R).lTensor k) := by
    simpa only [funext (affineAlgebra_lTensor_apply (R := R) (A := A) (B := B) (K := k))]
      using h.2
  obtain ⟨a,ha,hs⟩ := affineAlgebra_exists_away_surjective_of_relativeFibre q hf
  let A' := Localization.Away a
  let B' := Localization.Away (algebraMap A B a)
  let g := Localization.awayMapₐ (IsScalarTower.toAlgHom R A B) a
  let : Algebra A' B' := g.toRingHom.toAlgebra
  let : IsScalarTower R A' B' := IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  let gA := Localization.awayMapₐ (Algebra.ofId A B) a
  let : IsScalarTower A A' B' := IsScalarTower.of_algebraMap_eq fun a => (gA.commutes a).symm
  let j := (Algebra.linearMap B B').restrictScalars A
  let : IsLocalizedModule (Submonoid.powers a) j :=
    IsLocalizedModule.restrictScalars_powers a (Algebra.linearMap B B')
  let : Module.FinitePresentation A' B' := FinitePresentation.of_isBaseChange j
    ((isLocalizedModule_iff_isBaseChange (Submonoid.powers a) A' j).mp inferInstance)
  let : Module.Flat R B' := Module.Flat.trans R B B'
  have hqa : q ∈ Set.range (PrimeSpectrum.comap (algebraMap A A')) := by
    rw [PrimeSpectrum.localization_away_comap_range A' a]
    exact ha
  obtain ⟨p,hp⟩ := hqa
  have hp' : p.comap (algebraMap R A') = q.comap (algebraMap R A) := by
    rw [← hp, ← PrimeSpectrum.comap_comp_apply, ← IsScalarTower.algebraMap_eq R A A']
  have h₀ : Function.Bijective (Algebra.TensorProduct.map (AlgHom.id R k) g) :=
    affineAlgebra_tensor_awayMap_bijective a h
  have h₁ : Function.Injective (((Algebra.linearMap A' B').restrictScalars R).lTensor
      (p.comap (algebraMap R A')).asIdeal.ResidueField) := by
    rw [hp']
    intro x y hxy
    change ((Algebra.linearMap A' B').restrictScalars R).lTensor k x =
      ((Algebra.linearMap A' B').restrictScalars R).lTensor k y at hxy
    rw [affineAlgebra_lTensor_apply, affineAlgebra_lTensor_apply] at hxy
    exact h₀.1 hxy
  have hsurj : Function.Surjective (algebraMap A' B') := hs
  obtain ⟨b,hb,hi⟩ := affineAlgebra_exists_away_injective_of_relativeFibre hsurj p h₁
  refine ⟨a,ha,p,hp,b,hb,hi,?_⟩
  apply Localization.awayMap_surjective_iff.mpr
  intro y
  obtain ⟨x,hx⟩ := hsurj y
  change Localization.awayMap (algebraMap A B) a x = y at hx
  exact ⟨x,0,by simpa using hx⟩

end WP.AlgebraicGeometry
