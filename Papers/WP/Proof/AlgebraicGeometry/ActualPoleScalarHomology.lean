import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPoleFibreCriterion
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Comparison with the homology and constants of the actual Cartesian fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TensorProduct

namespace WP.AlgebraicGeometry

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
  (C : CochainComplex (ModuleCat.{0} R) ℕ) (E : CochainComplex (ModuleCat.{0} K) ℕ)

private abbrev d {A : Type} [CommRing A] (P : CochainComplex (ModuleCat.{0} A) ℕ) (n : ℕ) :=
  (P.d n (n + 1)).hom

variable (u : ∀ n, K ⊗[R] C.X n ≃ₗ[K] E.X n)
  (hu : ∀ n (z : K ⊗[R] C.X n), u (n + 1) ((d C n).baseChange K z) = d E n (u n z))

include hu in
/-- A Cartesian comparison transports the exact sequence from constants to degree zero. -/
theorem actualPoleScalarConstants_exact_of_equivs
    (i : R →ₗ[R] C.X 0) (j : K →ₗ[K] E.X 0)
    (hij : ∀ a, u 0 (actualPoleScalarConstants C K i a) = j a)
    (hj : Function.Exact j (d E 0)) :
    Function.Exact (actualPoleScalarConstants C K i) ((d C 0).baseChange K) := by
  intro z
  constructor
  · intro hz
    have hz' : d E 0 (u 0 z) = 0 := by rw [← hu, hz, map_zero]
    obtain ⟨a, ha⟩ := (hj _).mp hz'
    exact ⟨a, (u 0).injective ((hij a).trans ha)⟩
  · rintro ⟨a, rfl⟩
    apply (u 1).injective
    rw [hu, hij, map_zero]
    exact (hj _).mpr ⟨a, rfl⟩

include hu in
/-- Higher vanishing on the original fibre gives the tensor exactness needed for correction. -/
theorem actualPoleScalarHigher_exact_of_equivs (n : ℕ)
    (h : Function.Exact (d E (n + 1)) (d E (n + 2))) :
    Function.Exact ((d C (n + 1)).lTensor K) ((d C (n + 2)).lTensor K) := by
  change Function.Exact ((d C (n + 1)).baseChange K) ((d C (n + 2)).baseChange K)
  intro z
  constructor
  · intro hz
    have hz' : d E (n + 2) (u (n + 2) z) = 0 := by rw [← hu, hz, map_zero]
    obtain ⟨a, ha⟩ := (h _).mp hz'
    refine ⟨(u (n + 1)).symm a, (u (n + 2)).injective ?_⟩
    rw [hu, LinearEquiv.apply_symm_apply, ha]
  · rintro ⟨a, rfl⟩
    apply (u (n + 3)).injective
    rw [hu, hu, map_zero]
    exact (h _).mpr ⟨_, rfl⟩

private abbrev S := E.sc' 0 1 2

private abbrev T := ShortComplex.moduleCatMk ((d C 0).baseChange K) ((d C 1).baseChange K)
  (by
    apply LinearMap.ext
    intro z
    change (d C 1).baseChange K ((d C 0).baseChange K z) = 0
    apply (u 2).injective
    rw [hu, hu, map_zero]
    exact ConcreteCategory.congr_hom (E.d_comp_d 0 1 2) (u 0 z))

private def cycleEquiv :
    LinearMap.ker ((d C 1).baseChange K) ≃ₗ[K] LinearMap.ker (d E 1) where
  toFun x := ⟨u 1 x.val, by
    change d E 1 (u 1 x.val) = 0
    rw [← hu, LinearMap.mem_ker.mp x.property, map_zero]⟩
  invFun y := ⟨(u 1).symm y.val, by
    apply LinearMap.mem_ker.mpr
    apply (u 2).injective
    rw [hu, LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp y.property, map_zero]⟩
  left_inv x := Subtype.ext ((u 1).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((u 1).apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add (u 1) x.val y.val)
  map_smul' k x := Subtype.ext (map_smul (u 1) k x.val)

set_option maxHeartbeats 950000 in
-- Identify the concrete quotient and both categorical homology isomorphisms.
/-- The same degree-one quotient used by the finite coefficient criterion computes
the native first homology of the actual fibre complex via the given cochain comparison. -/
def actualPoleScalarH1Equiv : ActualPoleScalarH1 C K ≃ₗ[K] E.homology 1 := by
  let a := (T C E u hu).moduleCatToCycles
  let b := (S E).moduleCatToCycles
  let e := cycleEquiv C E u hu
  have he (x : K ⊗[R] C.X 0) : e (a x) = b (u 0 x) := Subtype.ext (hu 0 x)
  have hr : (LinearMap.range a).map e.toLinearMap = LinearMap.range b := by
    ext y
    constructor
    · rintro ⟨x, ⟨w, rfl⟩, rfl⟩
      exact ⟨u 0 w, (he w).symm⟩
    · rintro ⟨w, rfl⟩
      refine ⟨a ((u 0).symm w), ⟨_, rfl⟩, ?_⟩
      exact (he _).trans (congrArg b ((u 0).apply_symm_apply w))
  exact Submodule.Quotient.equiv (LinearMap.range a) (LinearMap.range b) e hr ≪≫ₗ
    (S E).moduleCatHomologyIso.toLinearEquiv.symm ≪≫ₗ
    (E.homologyIsoSc' 0 1 2
      (ComplexShape.prev_eq' _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl))
      (ComplexShape.next_eq' _ (show (ComplexShape.up ℕ).Rel 1 2 from rfl))).toLinearEquiv.symm

end WP.AlgebraicGeometry
