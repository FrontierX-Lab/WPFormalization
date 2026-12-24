import Mathlib.RingTheory.Grassmannian
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A quotient admits coordinate pivot bases on a cover by basic opens of its original base. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

open Module LocalizedModule

/-- Every prime of the test algebra lies in a principal open where the actual columns chosen
from the original basis give an isomorphism with the quotient. -/
theorem actualGrassmannian_exists_basicOpen_pivot {R M ι : Type} [CommRing R]
    [AddCommGroup M] [Module R M] [Finite ι] {r : ℕ} (b : Basis ι R M)
    (N : Module.Grassmannian R M r) (p : Ideal R) [p.IsPrime] :
    ∃ (a : R) (i : Fin r → ι), a ∉ p ∧ Function.Injective i ∧
      Function.Bijective (LocalizedModule.map (Submonoid.powers a)
        (Finsupp.linearCombination R (fun j => N.toSubmodule.mkQ (b (i j))))) := by
  classical
  let Q := M ⧸ N.toSubmodule
  let Rp := Localization.AtPrime p
  let v : ι → Q := N.toSubmodule.mkQ ∘ b
  let l := LocalizedModule.mkLinearMap p.primeCompl Q
  have hQ : Module.FinitePresentation R Q := Module.finitePresentation_of_projective R Q
  have hv : Submodule.span R (Set.range v) = ⊤ := by
    unfold v
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)
  have hp : Submodule.span Rp (Set.range (l ∘ v)) = ⊤ := by
    rw [Set.range_comp]
    exact span_eq_top_of_isLocalizedModule Rp p.primeCompl l hv
  obtain ⟨κ, f, basis, hBasis⟩ := Module.exists_basis_of_span_of_flat (l ∘ v) hp
  have hf : Function.Injective f := by
    intro i j h
    apply basis.injective
    rw [hBasis, hBasis, h]
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype κ := Fintype.ofInjective f hf
  have hr : Module.finrank Rp (LocalizedModule p.primeCompl Q) = r :=
    N.rankAtStalk_eq ⟨p, inferInstance⟩
  let e := Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis basis).symm.trans hr)
  let c := basis.reindex e
  let i := f ∘ e.symm
  let φ := Finsupp.linearCombination R (v ∘ i)
  let u : (Fin r →₀ R) →ₗ[R] (Fin r →₀ Rp) :=
    Finsupp.mapRange.linearMap (Algebra.linearMap R Rp)
  have hφ : Function.Bijective (IsLocalizedModule.map p.primeCompl u l φ) := by
    have hc : l ∘ (v ∘ i) = ⇑c := by
      funext j
      dsimp only [c]
      rw [Basis.reindex_apply, hBasis]
      rfl
    change Function.Bijective (IsLocalizedModule.map p.primeCompl
      (Finsupp.mapRange.linearMap (Algebra.linearMap R Rp)) l
      (Finsupp.linearCombination R (v ∘ i)))
    rw [IsLocalizedModule.map_linearCombination, hc, ← c.coe_repr_symm]
    exact c.repr.symm.bijective
  obtain ⟨a, ha, h⟩ := Module.FinitePresentation.exists_notMem_bijective φ p u l hφ
  exact ⟨a, i, ha, hf.comp e.symm.injective, h⟩

end WP.AlgebraicGeometry
