import Papers.WP.Proof.AlgebraicGeometry.ActualBranchRelativeLattice

/-! The total quotient fields give a finite lattice for any reduced generic cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {V A B : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing A] [IsDomain A] [Algebra V A] [Module.IsTorsionFree V A] [Algebra.FiniteType V A]
    [CommRing B] [Algebra A B]

theorem relative_components (hv : ∀ a : V, a ≠ 0 → IsUnit (algebraMap A B (algebraMap V A a)))
    {I : Type} [Finite I] (L : I → Type) [∀ i, Field (L i)] [∀ i, Algebra A (L i)]
    (hi : ∀ i, Function.Injective (algebraMap A (L i)))
    [∀ i, Module.Finite A (integralClosure A (L i))]
    (f : B →ₐ[A] ((i : I) → L i)) (hf : Function.Injective f) :
    Module.Finite A (integralClosure A B) := by
  let M (i : I) := integralClosure A (L i)
  let g : ((i : I) → M i) →ₐ[A] ((i : I) → L i) :=
    AlgHom.pi (fun i => (M i).val.comp (Pi.evalAlgHom A (fun i => M i) i))
  let : Module.IsTorsionFree A ((i : I) → L i) :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr (by
      intro a x hx
      by_cases ha : a = 0
      · exact Or.inl ha
      right
      funext i
      have h : algebraMap A (L i) a * x i = 0 := by
        rw [← Algebra.smul_def]
        exact congrFun hx i
      exact (mul_eq_zero.mp h).resolve_left ((map_ne_zero_iff _ (hi i)).mpr ha))
  have hg : Function.Injective g := by
    intro x y he
    exact funext fun i => Subtype.ext (congrFun he i)
  apply relative_lattice hv f g hf hg
  intro x hx
  refine ⟨fun i => ⟨f x i, ?_⟩, rfl⟩
  exact hx.map ((Pi.evalAlgHom A L i).comp f)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
