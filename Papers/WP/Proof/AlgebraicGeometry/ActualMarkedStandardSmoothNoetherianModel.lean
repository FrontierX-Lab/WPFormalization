import Mathlib.RingTheory.Smooth.NoetherianDescent

/-! Finite coefficients for the actual standard smooth affine chart
and all of its finitely many original sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1250000 in
-- The presented base includes the actual marked evaluation of each generation variable.
/-- A standard smooth affine algebra of given relative dimension and any
finite family of its original sections and chart functions have one
common finite-coefficient model, whose actual scalar extension recovers
all of those sections and functions. -/
theorem actualMarkedStandardSmooth_exists_finiteCoefficientModel
    {K R A : Type} [CommRing K] [CommRing R] [CommRing A] [Algebra K R] [Algebra R A]
    (n : ℕ) [IsStandardSmoothOfRelativeDimension n R A]
    {M J : Type} [Finite M] [Finite J] (mark : M → (A →ₐ[R] R)) (chart : J → A) :
    ∃ (R₀ : Subalgebra K R) (A₀ : Type) (_ : CommRing A₀) (_ : Algebra R₀ A₀),
      R₀.FG ∧ IsStandardSmoothOfRelativeDimension n R₀ A₀ ∧
        ∃ (mark₀ : M → (A₀ →ₐ[R₀] R₀)) (chart₀ : J → A₀) (e : R ⊗[R₀] A₀ ≃ₐ[R] A),
          (∀ (m : M) (r : R) (s : A₀),
            mark m (e (r ⊗ₜ[R₀] s)) = r * algebraMap R₀ R (mark₀ m s)) ∧
          ∀ j, e ((1 : R) ⊗ₜ[R₀] chart₀ j) = chart j := by
  classical
  obtain ⟨ι, σ, _, _, P, hP⟩ := IsStandardSmoothOfRelativeDimension.out (n := n) (R := R) (S := A)
  have hSurj : Function.Surjective (MvPolynomial.aeval (R := R) P.val) := by
    intro a
    obtain ⟨b, hb⟩ := P.algebraMap_surjective a
    exact ⟨b, (P.toGenerators.algebraMap_apply b).symm.trans hb⟩
  let poly (j : J) : MvPolynomial ι R := (hSurj (chart j)).choose
  have hPoly (j : J) : MvPolynomial.aeval (R := R) P.val (poly j) = chart j :=
    (hSurj (chart j)).choose_spec
  let values : Set R := Set.range (fun a : M × ι => mark a.1 (P.val a.2))
  let chartCoeffs : Set R := ⋃ j, (poly j).coeffs
  let coeffs := (P.coeffs ∪ values) ∪ chartCoeffs
  let R₀ := Algebra.adjoin K coeffs
  have hFG : R₀.FG := by
    have hCharts : chartCoeffs.Finite := Set.finite_iUnion fun j => (poly j).coeffs.finite_toSet
    have hFinite : coeffs.Finite := (P.finite_coeffs.union (Set.finite_range _)).union hCharts
    refine ⟨hFinite.toFinset, ?_⟩
    rw [hFinite.coe_toFinset]
  let : P.HasCoeffs R₀ := ⟨fun r hr =>
    ⟨⟨r, Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ hr))⟩, rfl⟩⟩
  let A₀ := P.ModelOfHasCoeffs R₀
  let v (m : M) (i : ι) : R₀ :=
    ⟨mark m (P.val i), Algebra.subset_adjoin
      (Set.mem_union_left _ (Set.mem_union_right _ ⟨(m, i), rfl⟩))⟩
  have hEval (m : M) (a : MvPolynomial ι R₀) :
      algebraMap R₀ R (MvPolynomial.aeval (v m) a) = mark m (MvPolynomial.aeval P.val a) := by
    let f := (Algebra.ofId R₀ R).comp (MvPolynomial.aeval (v m))
    let g := ((mark m).restrictScalars R₀).comp (MvPolynomial.aeval P.val)
    have h : f = g := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [f, g, AlgHom.comp_apply, MvPolynomial.aeval_X]
      rfl
    exact congrArg (fun l : MvPolynomial ι R₀ →ₐ[R₀] R => l a) h
  let I := Ideal.span (Set.range (P.relationOfHasCoeffs R₀))
  let mark₀ (m : M) : A₀ →ₐ[R₀] R₀ :=
    Ideal.Quotient.liftₐ I (MvPolynomial.aeval (v m)) <| by
      simp_rw [← RingHom.mem_ker, ← SetLike.le_def, I, Ideal.span_le]
      rintro a ⟨i, rfl⟩
      change MvPolynomial.aeval (v m) (P.relationOfHasCoeffs R₀ i) = 0
      apply Subtype.val_injective
      change algebraMap R₀ R (MvPolynomial.aeval (v m) (P.relationOfHasCoeffs R₀ i)) = 0
      rw [hEval, P.aeval_val_relationOfHasCoeffs R₀, map_zero]
  have hChartLift (j : J) : poly j ∈ Set.range (MvPolynomial.map (algebraMap R₀ R)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro r hr
    exact ⟨⟨r, Algebra.subset_adjoin
      (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨j, hr⟩))⟩, rfl⟩
  let chart₀ (j : J) : A₀ := Ideal.Quotient.mk I (hChartLift j).choose
  let e := P.tensorModelOfHasCoeffsEquiv R₀
  refine ⟨R₀, A₀, inferInstance, inferInstance, hFG, ⟨_, _, _, inferInstance, P.ofHasCoeffs R₀, hP⟩,
    mark₀, chart₀, e, ?_, ?_⟩
  · intro m r s
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
    change mark m (P.tensorModelOfHasCoeffsEquiv R₀ (r ⊗ₜ[R₀] a)) = _
    rw [P.tensorModelOfHasCoeffsEquiv_tmul, map_mul, (mark m).commutes, ← hEval]
    rfl
  · intro j
    change P.tensorModelOfHasCoeffsEquiv R₀ ((1 : R) ⊗ₜ[R₀] (hChartLift j).choose) = _
    rw [P.tensorModelOfHasCoeffsEquiv_tmul, map_one, one_mul, ← MvPolynomial.aeval_map_algebraMap R,
      (hChartLift j).choose_spec]
    exact hPoly j

end WP.AlgebraicGeometry.MarkedCurves
