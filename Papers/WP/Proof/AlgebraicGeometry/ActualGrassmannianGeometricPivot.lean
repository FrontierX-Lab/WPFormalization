import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Grassmannian

/-! Every field-valued quotient Grassmannian point admits a coordinate pivot chart. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

open Module

/-- The basis vectors of the original free source contain a pivot set for the actual field-valued
quotient, with exactly the specified quotient rank. -/
theorem actualGrassmannian_has_coordinatePivot {K M ι : Type*} [Field K]
    [AddCommGroup M] [Module K M] [Finite ι] (r : ℕ) (b : Basis ι K M)
    (N : Module.Grassmannian K M r) :
    ∃ (f : Fin r → ι) (e : Basis (Fin r) K (M ⧸ N.toSubmodule)),
      Function.Injective f ∧ ∀ j, e j = N.toSubmodule.mkQ (b (f j)) := by
  classical
  let q := N.toSubmodule.mkQ
  let E := Set.range (fun i => q (b i))
  have hSpan : Submodule.span K E = ⊤ := by
    change Submodule.span K (Set.range (q ∘ b)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)
  let basis := Basis.ofSpan hSpan.ge
  have hLift (j : _) : ∃ i : ι, q (b i) = basis j := Basis.ofSpan_subset hSpan.ge ⟨j, rfl⟩
  choose pivot hpivot using hLift
  have hInjective : Function.Injective pivot := fun i j h =>
    basis.injective ((hpivot i).symm.trans ((congrArg (fun k => q (b k)) h).trans (hpivot j)))
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ := Fintype.ofInjective pivot hInjective
  let p : PrimeSpectrum K := ⟨⊥, inferInstance⟩
  have hr : Module.finrank K (M ⧸ N.toSubmodule) = r := by
    have heq := N.rankAtStalk_eq p
    rw [Module.rankAtStalk_eq_finrank_of_free] at heq
    exact heq
  have hc : Fintype.card _ = r := (Module.finrank_eq_card_basis basis).symm.trans hr
  let reindex := Fintype.equivFinOfCardEq hc
  refine ⟨pivot ∘ reindex.symm, basis.reindex reindex, hInjective.comp reindex.symm.injective, ?_⟩
  intro j
  rw [Basis.reindex_apply]
  exact (hpivot (reindex.symm j)).symm

end WP.AlgebraicGeometry
