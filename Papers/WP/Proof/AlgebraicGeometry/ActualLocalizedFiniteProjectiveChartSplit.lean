import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.BaseChange

/-! A finite projective chart keeps its genuine free retract after
localizing to its specified coefficient overlap. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

variable {P L C E : Type} [CommRing P] [CommRing L] [Algebra P L]
  [AddCommGroup C] [AddCommGroup E] [Module P C] [Module P E] [Module L E]
  [IsScalarTower P L E] (S : Submonoid P) [hSL : IsLocalization S L]
  (r : C →ₗ[P] E) [hr : IsLocalizedModule S r]

/-- The coefficientwise scalar map on the chosen free chart module. -/
abbrev actualLocalizedProjectiveFreeRestriction (n : ℕ) :
    (Fin n →₀ P) →ₗ[P] (Fin n →₀ L) :=
  Finsupp.mapRange.linearMap (Algebra.linearMap P L)

include hSL hr in
/-- A polynomial finite projective chart split extends to the actual
localization, and both split maps retain their chart coefficients. -/
theorem actualFiniteProjectiveChart_exists_localizedSplit
    [Module.Finite P C] [Module.Projective P C] :
    ∃ (n : ℕ) (i : C →ₗ[P] (Fin n →₀ P)) (s : (Fin n →₀ P) →ₗ[P] C)
      (I : E →ₗ[L] (Fin n →₀ L)) (P₀ : (Fin n →₀ L) →ₗ[L] E),
      s.comp i = LinearMap.id ∧ P₀.comp I = LinearMap.id ∧
      (∀ x, I (r x) = actualLocalizedProjectiveFreeRestriction (P := P) (L := L) n (i x)) ∧
      (∀ x, P₀ (actualLocalizedProjectiveFreeRestriction (P := P) (L := L) n x) = r (s x)) := by
  obtain ⟨n, p, j, _, _, hp⟩ := Module.Finite.exists_comp_eq_id_of_projective P C
  let b := Finsupp.linearEquivFunOnFinite P P (Fin n)
  let i := b.symm.toLinearMap.comp j
  let s := p.comp b.toLinearMap
  have hs : s.comp i = LinearMap.id := by
    ext x
    change p (b (b.symm (j x))) = x
    rw [b.apply_symm_apply]
    exact LinearMap.congr_fun hp x
  let f := actualLocalizedProjectiveFreeRestriction (P := P) (L := L) n
  let P₀ := IsLocalizedModule.mapExtendScalars S f r L s
  let I := IsLocalizedModule.mapExtendScalars S r f L i
  have hI (x : C) : I (r x) = f (i x) := by
    simp only [I, IsLocalizedModule.mapExtendScalars_apply_apply, IsLocalizedModule.map_apply]
  have hP (x : Fin n →₀ P) : P₀ (f x) = r (s x) := by
    simp only [P₀, IsLocalizedModule.mapExtendScalars_apply_apply, IsLocalizedModule.map_apply]
  refine ⟨n, i, s, I, P₀, hs, ?_, hI, hP⟩
  apply LinearMap.restrictScalars_injective P
  apply IsLocalizedModule.linearMap_ext S r r
  ext x
  change P₀ (I (r x)) = r x
  rw [hI, hP]
  exact congrArg r (LinearMap.congr_fun hs x)

end WP.AlgebraicGeometry
