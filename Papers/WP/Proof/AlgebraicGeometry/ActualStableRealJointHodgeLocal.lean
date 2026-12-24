import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! # Constant fibre dimension over a reduced local ring -/

open IsLocalRing TensorProduct Module
open scoped TensorProduct

noncomputable section

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

/-- Over a reduced local ring a finite module of constant fibre dimension is free.
Lift a basis at the closed point. Every relation between the lifts vanishes in
every residue field, hence has coefficients in the nilradical. -/
theorem local_free {R : Type} [CommRing R] [IsLocalRing R] [IsReduced R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (g : ℕ) (h : ∀ p : PrimeSpectrum R,
      finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M) = g) :
    Module.Free R M := by
  have hclosed : finrank (ResidueField R) (ResidueField R ⊗[R] M) = g := by
    let : Algebra (ResidueField R) (maximalIdeal R).ResidueField :=
      inferInstanceAs (Algebra (R ⧸ maximalIdeal R) (maximalIdeal R).ResidueField)
    let : IsScalarTower R (ResidueField R) (maximalIdeal R).ResidueField :=
      inferInstanceAs (IsScalarTower R (R ⧸ maximalIdeal R) (maximalIdeal R).ResidueField)
    let K := (maximalIdeal R).ResidueField
    let e := AlgebraTensorModule.cancelBaseChange R (ResidueField R) K K M
    exact (Module.finrank_baseChange (R := K)).symm.trans
      (e.finrank_eq.trans (h ⟨maximalIdeal R, inferInstance⟩))
  let b := Module.finBasisOfFinrankEq _ _ hclosed
  choose v hv using fun i ↦
    TensorProduct.mk_surjective R M (ResidueField R) residue_surjective (b i)
  have hspan := IsLocalRing.span_eq_top_of_tmul_eq_basis v b hv
  refine Module.Free.of_basis (Basis.mk ?_ hspan.ge)
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  suffices c i ∈ nilradical R by
    rw [nilradical_eq_zero] at this
    exact Ideal.mem_bot.mp this
  change c i ∈ (⊥ : Ideal R).radical
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  intro J hJ
  let : J.IsPrime := hJ.2
  let w := (TensorProduct.mk R J.ResidueField M 1) ∘ v
  have hw : Submodule.span J.ResidueField (Set.range w) = ⊤ := by
    unfold w
    rw [Set.range_comp, ← Submodule.baseChange_span, hspan,
      Submodule.baseChange_top]
  have hind := linearIndependent_of_top_le_span_of_card_eq_finrank hw.ge
    ((Fintype.card_fin g).trans (h ⟨J, inferInstance⟩).symm)
  apply Ideal.algebraMap_residueField_eq_zero.mp
  refine Fintype.linearIndependent_iff.mp hind (fun j ↦ algebraMap R J.ResidueField (c j)) ?_ i
  simp only [w, Function.comp_apply, TensorProduct.mk_apply, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
    ← TensorProduct.tmul_sum, hc, TensorProduct.tmul_zero]

end WP.AlgebraicGeometry.MarkedCurves.Hodge
