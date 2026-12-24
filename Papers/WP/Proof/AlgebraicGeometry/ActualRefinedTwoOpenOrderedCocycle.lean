import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechObstructionRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechDegreeOne
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Real two-open obstruction classes as cocycles on the bounded affine Čech complex. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

variable {R : Type} [CommRing R] {X : Scheme.{0}} {m : ℕ}
  (F : TopCat.Sheaf (ModuleCat.{0} R) X) (O : Bool → X.Opens)
  (U : Fin m → X.Opens) (label : Fin m → Bool) (hU : ∀ i, U i ≤ O (label i))

private abbrev C := actualFiniteOrderedCechComplex F U
private abbrev B := actualTwoOpenObstructionOnRefinement F O U label hU
private abbrev A := actualTwoOpenRefinementCocycle F O U label hU
private abbrev E := actualFiniteOrderedCechOneCyclesEquiv F U

/-- The ordered cycle is the original two-open refinement cocycle on the same affine cover. -/
def actualRefinedTwoOpenOrderedCocycle : F.obj.obj (op (O false ⊓ O true)) →ₗ[R]
    LinearMap.ker ((C F U).d 1 2).hom := (E F U).toLinearMap.comp (A F O U label hU)

/-- The ordered differential detects the zero class of the original two-open obstruction. -/
theorem actualRefinedTwoOpenOrderedCocycle_mem_boundary_iff
    (x : F.obj.obj (op (O false ⊓ O true))) :
    (actualRefinedTwoOpenOrderedCocycle F O U label hU x).val ∈
      LinearMap.range ((C F U).d 0 1).hom ↔
      B F O U label hU x = 0 := by
  change (E F U (A F O U label hU x)).val ∈ _ ↔ _
  rw [actualFiniteOrderedCechOneCyclesEquiv_mem_boundary_iff,
    actualTwoOpenObstructionOnRefinement_eq_cocycleClass]
  exact (Submodule.Quotient.mk_eq_zero _).symm

/-- When the original refined obstruction is one-dimensional, any nonzero
two-open class supplies precisely the missing direction in ordered degree one. -/
theorem actualRefinedTwoOpenOrderedCocycle_span_cycles_of_finrankOne
    {K : Type} [Field K] (G : TopCat.Sheaf (ModuleCat.{0} K) X)
    (hGenus : Module.finrank K (OpenCoverLinearCechH1 G U) = 1)
    (x : G.obj.obj (op (O false ⊓ O true))) (hx : B G O U label hU x ≠ 0)
    (w : LinearMap.ker ((C G U).d 1 2).hom) :
    ∃ a : (C G U).X 0, ∃ r : K,
      (C G U).d 0 1 a + r • (actualRefinedTwoOpenOrderedCocycle G O U label hU x).val = w.val := by
  let e := E G U
  let f := A G O U label hU
  let T := LinearMap.range (openCoverZeroLinearDifferential G U)
  let π := T.mkQ
  let v := e.symm w
  have hNonzero : π (f x) ≠ 0 := hx
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hGenus hNonzero (π v)
  have hDiff : π (v - r • f x) = 0 := by rw [map_sub, map_smul, hr, sub_self]
  have hB : (e (v - r • f x)).val ∈ LinearMap.range ((C G U).d 0 1).hom :=
    (actualFiniteOrderedCechOneCyclesEquiv_mem_boundary_iff G U _).mpr
      ((Submodule.Quotient.mk_eq_zero _).mp hDiff)
  obtain ⟨a, ha⟩ := hB
  refine ⟨a, r, ?_⟩
  change (C G U).d 0 1 a = (e (v - r • f x)).val at ha
  rw [ha, map_sub, map_smul, show e v = w from e.apply_symm_apply w]
  change (w.val - r • (e (f x)).val) + r • (e (f x)).val = w.val
  exact sub_add_cancel _ _

end WP.AlgebraicGeometry.AffineH1
