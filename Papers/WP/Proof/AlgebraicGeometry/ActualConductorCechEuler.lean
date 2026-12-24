import Mathlib.Algebra.Exact.Sequence
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! The degree-zero and degree-one dimension identity for the conductor sequence. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The degree-zero and degree-one terms of a short exact sequence of
ordered Čech complexes give the conductor's Euler characteristic identity
when the branch conductor has vanishing first cohomology. -/
theorem actualConductorCechEuler {K : Type*} [Field K]
    (S : ShortComplex (CochainComplex (ModuleCat K) ℕ)) (hS : S.ShortExact)
    [FiniteDimensional K (S.X₁.homology 0)] [FiniteDimensional K (S.X₂.homology 0)]
    [FiniteDimensional K (S.X₃.homology 0)] [FiniteDimensional K (S.X₁.homology 1)]
    [FiniteDimensional K (S.X₂.homology 1)] (hZero : Subsingleton (S.X₃.homology 1)) :
    Module.finrank K (S.X₁.homology 0) + Module.finrank K (S.X₃.homology 0) +
        Module.finrank K (S.X₂.homology 1) =
      Module.finrank K (S.X₂.homology 0) + Module.finrank K (S.X₁.homology 1) := by
  let a := (HomologicalComplex.homologyMap S.f 0).hom
  let b := (HomologicalComplex.homologyMap S.g 0).hom
  let h01 : (ComplexShape.up ℕ).Rel 0 1 := rfl
  let δ := (hS.δ 0 1 h01).hom
  let c := (HomologicalComplex.homologyMap S.f 1).hom
  let d := (HomologicalComplex.homologyMap S.g 1).hom
  let : Mono S.f := hS.mono_f
  let : Mono (S.f.f 0) := inferInstanceAs (Mono ((HomologicalComplex.eval _ _ 0).map S.f))
  have ha : Function.Injective a := (ModuleCat.mono_iff_injective _).mp
    (HomologicalComplex.mono_homologyMap_of_mono_of_not_rel S.f 0 (by
      intro i
      change ¬i + 1 = 0
      omega))
  have hab : Function.Exact a b :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hS.homology_exact₂ 0)
  have hbδ : Function.Exact b δ :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hS.homology_exact₃ 0 1 h01)
  have hδc : Function.Exact δ c :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hS.homology_exact₁ 0 1 h01)
  have hcd : Function.Exact c d :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hS.homology_exact₂ 1)
  let : Subsingleton (S.X₃.homology 1) := hZero
  have hd : Function.Surjective d := fun y => ⟨0, Subsingleton.elim _ _⟩
  let : FiniteDimensional K (S.X₃.homology 1) := Module.Finite.of_surjective d hd
  have hEuler := Module.sum_neg_one_pow_finrank_eq_zero_of_exact_six a b δ c d ha hab hbδ hδc hcd hd
  have hLast : Module.finrank K (S.X₃.homology 1) = 0 := Module.finrank_zero_of_subsingleton
  omega

end WP.AlgebraicGeometry.MarkedCurves
