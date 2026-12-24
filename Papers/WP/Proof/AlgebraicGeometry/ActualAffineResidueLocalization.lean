import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeFibreBijection
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.Localization.Away.Basic

/-! The module-level residue comparison reads on the literal principal affine rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry

open TensorProduct

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
  [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- Away localization of the actual algebra map is the localized module map
through the canonical identifications. -/
theorem affineAlgebra_awayMap_comparison (a : A) :
    (Function.Surjective (Localization.awayMap (algebraMap A B) a) ↔
      Function.Surjective (LocalizedModule.map (Submonoid.powers a) (Algebra.linearMap A B))) ∧
    (Function.Injective (Localization.awayMap (algebraMap A B) a) ↔
      Function.Injective (LocalizedModule.map (Submonoid.powers a) (Algebra.linearMap A B))) := by
  let T := Submonoid.powers a
  let A' := Localization.Away a
  let B' := Localization.Away (algebraMap A B a)
  let f := Algebra.linearMap A B
  let i := Algebra.linearMap A A'
  let j := (Algebra.linearMap B B').restrictScalars A
  let : IsLocalizedModule T j := IsLocalizedModule.restrictScalars_powers a (Algebra.linearMap B B')
  let E := IsLocalizedModule.iso T i
  let F := IsLocalizedModule.iso T j
  let G := Localization.awayMapₐ (Algebra.ofId A B) a
  let D := LocalizedModule.map T f
  have h : G.toLinearMap ∘ₗ E.toLinearMap = F.toLinearMap ∘ₗ D := by
    apply IsLocalizedModule.ext T (LocalizedModule.mkLinearMap T A) (IsLocalizedModule.map_units j)
    apply LinearMap.ext
    intro z
    change G (E (LocalizedModule.mk z 1)) = F (D (LocalizedModule.mk z 1))
    rw [show E (LocalizedModule.mk z 1) = i z from IsLocalizedModule.iso_mk_one T i z]
    have hd : D (LocalizedModule.mk z 1) = LocalizedModule.mk (f z) 1 := by
      change IsLocalizedModule.map T (LocalizedModule.mkLinearMap T A)
        (LocalizedModule.mkLinearMap T B) f (LocalizedModule.mkLinearMap T A z) =
          LocalizedModule.mkLinearMap T B (f z)
      rw [IsLocalizedModule.map_apply]
    rw [hd]
    rw [show F (LocalizedModule.mk (f z) 1) = j (f z) from IsLocalizedModule.iso_mk_one T j _]
    change G (algebraMap A A' z) = algebraMap B B' (algebraMap A B z)
    rw [G.commutes, ← IsScalarTower.algebraMap_apply]
    rfl
  have hh (z : LocalizedModule T A) : G (E z) = F (D z) := LinearMap.congr_fun h z
  change (Function.Surjective G ↔ Function.Surjective D) ∧
    (Function.Injective G ↔ Function.Injective D)
  constructor
  · constructor
    · intro hG y
      obtain ⟨x,hx⟩ := hG (F y)
      obtain ⟨z,rfl⟩ := E.surjective x
      exact ⟨z,F.injective ((hh z).symm.trans hx)⟩
    · intro hD y
      obtain ⟨z,rfl⟩ := F.surjective y
      obtain ⟨x,hx⟩ := hD z
      exact ⟨E x,(hh x).trans (congrArg F hx)⟩
  · constructor
    · intro hG x y hxy
      exact E.injective (hG ((hh x).trans ((congrArg F hxy).trans (hh y).symm)))
    · intro hD x y hxy
      obtain ⟨z,rfl⟩ := E.surjective x
      obtain ⟨w,rfl⟩ := E.surjective y
      exact congrArg E (hD (F.injective ((hh z).symm.trans (hxy.trans (hh w)))))

/-- A literal base-residue surjection becomes surjective on a principal chart of the original
relative affine map. -/
theorem affineAlgebra_exists_away_surjective_of_relativeFibre [Module.Finite A B]
    (q : PrimeSpectrum A) (h : Function.Surjective
      (((Algebra.linearMap A B).restrictScalars R).lTensor
        (q.comap (algebraMap R A)).asIdeal.ResidueField)) :
    ∃ a ∉ q.asIdeal, Function.Surjective (Localization.awayMap (algebraMap A B) a) := by
  obtain ⟨a,ha,hs⟩ := affineModule_exists_away_surjective_of_relativeFibre
    (Algebra.linearMap A B) q h
  exact ⟨a,ha,(affineAlgebra_awayMap_comparison (B := B) a).1.mpr hs⟩

/-- A literal base-residue injection of an already surjective map becomes injective on a
principal chart of the original relative affine map. -/
theorem affineAlgebra_exists_away_injective_of_relativeFibre
    [Module.FinitePresentation A B] [Module.Flat R B] (hAB : Function.Surjective (algebraMap A B))
    (q : PrimeSpectrum A) (h : Function.Injective
      (((Algebra.linearMap A B).restrictScalars R).lTensor
        (q.comap (algebraMap R A)).asIdeal.ResidueField)) :
    ∃ a ∉ q.asIdeal, Function.Injective (Localization.awayMap (algebraMap A B) a) := by
  obtain ⟨a,ha,hi⟩ := affineModule_exists_away_injective_of_relativeFibre
    (Algebra.linearMap A B) hAB q h
  exact ⟨a,ha,(affineAlgebra_awayMap_comparison (B := B) a).2.mpr hi⟩

end WP.AlgebraicGeometry
