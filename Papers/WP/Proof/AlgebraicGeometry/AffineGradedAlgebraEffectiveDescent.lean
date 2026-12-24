import Papers.WP.Proof.AlgebraicGeometry.AffineAlgebraEffectiveDescent
import Mathlib.RingTheory.GradedAlgebra.TensorProduct

/-! Effective descent of the actual grading on the invariant algebra of
a graded affine coaction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open TensorProduct
open scoped DirectSum

namespace WP.AlgebraicGeometry.AffineDescent.AffineAlgebraDescentDatum

variable {R S A : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
  (D : AffineAlgebraDescentDatum R S A)
  (G : ℕ → Submodule S A) [GradedAlgebra G]

private abbrev restrictedGrade (n : ℕ) : Submodule R A := (G n).restrictScalars R

private abbrev coverGrade (n : ℕ) : Submodule S (S ⊗[R] A) := (restrictedGrade (R := R) G n).baseChange S

/-- The degree (n) part of the original invariant algebra is the
inverse image of degree (n) under its literal algebra inclusion. -/
def invariantGrade (n : ℕ) : Submodule R D.invariant :=
  (restrictedGrade (R := R) G n).comap D.invariant.val.toLinearMap

private instance invariantGrade_gradedMonoid : SetLike.GradedMonoid (invariantGrade D G) where
  one_mem := SetLike.one_mem_graded G
  mul_mem i j := by
    intro a b ha hb
    change (a : A) * (b : A) ∈ G (i + j)
    exact SetLike.mul_mem_graded (show (a : A) ∈ G i from ha) (show (b : A) ∈ G j from hb)

/-- A graded coaction keeps the homogeneous components of every
invariant element inside the actual invariant algebra. -/
theorem invariant_component_mem
    (hD : ∀ n ⦃a : A⦄, a ∈ G n → D.coaction a ∈ coverGrade (R := R) G n)
    (x : D.invariant) (n : ℕ) :
    ((DirectSum.decompose (restrictedGrade (R := R) G) (x : A) n : restrictedGrade (R := R) G n) : A) ∈
      D.invariant := by
  let K := fun n => (coverGrade (R := R) G n).restrictScalars R
  let d : restrictedGrade (R := R) G →ₐᵍ[R] K :=
    { D.coaction.restrictScalars R with map_mem := fun {n} {_a} ha => hD n ha }
  let i : restrictedGrade (R := R) G →ₐᵍ[R] K := GradedAlgHom.includeRight S (restrictedGrade (R := R) G)
  have h : d (x : A) = i (x : A) := by
    change D.coaction (x : A) = (1 : S) ⊗ₜ[R] (x : A)
    exact x.property
  change d (DirectSum.decompose (restrictedGrade (R := R) G) (x : A) n) =
    i (DirectSum.decompose (restrictedGrade (R := R) G) (x : A) n)
  rw [map_directSumDecompose (restrictedGrade (R := R) G) K d,
    map_directSumDecompose (restrictedGrade (R := R) G) K i, h]

private def includeGrade (n : ℕ) : invariantGrade D G n →+ restrictedGrade (R := R) G n where
  toFun x := ⟨x.val.val, x.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private def includeSum : (⨁ n, invariantGrade D G n) →+ ⨁ n, restrictedGrade (R := R) G n :=
  DirectSum.map (includeGrade D G)

private theorem includeSum_injective : Function.Injective (includeSum D G) := by
  apply (DirectSum.map_injective _).mpr
  intro n x y h
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun v : restrictedGrade (R := R) G n => (v : A)) h

private theorem recompose_includeSum (z : ⨁ n, invariantGrade D G n) :
    (DirectSum.coeAddMonoidHom (restrictedGrade (R := R) G) (includeSum D G z)) =
      (DirectSum.coeAddMonoidHom (invariantGrade D G) z : D.invariant).val := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of i z => simp [includeSum, includeGrade]
  | add x y hx hy => simp [hx, hy]

/-- The same descended invariant algebra now carries the grading induced
by the specified grading of the original cover algebra. -/
@[instance_reducible]
def invariantGradedAlgebra
    (hD : ∀ n ⦃a : A⦄, a ∈ G n → D.coaction a ∈ coverGrade (R := R) G n) :
    GradedAlgebra (invariantGrade D G) := by
  classical
  have internal : DirectSum.IsInternal (invariantGrade D G) := by
    constructor
    · intro x y h
      apply includeSum_injective D G
      apply (DirectSum.decompose (restrictedGrade (R := R) G)).symm.injective
      change DirectSum.coeAddMonoidHom (restrictedGrade (R := R) G) (includeSum D G x) =
        DirectSum.coeAddMonoidHom (restrictedGrade (R := R) G) (includeSum D G y)
      rw [recompose_includeSum, recompose_includeSum, h]
    · intro x
      let a := DirectSum.decompose (restrictedGrade (R := R) G) (x : A)
      let b : ⨁ i, invariantGrade D G i :=
        DirectSum.mk _ a.support
          (fun i => ⟨⟨(a i).val, invariant_component_mem D G hD x i⟩, (a i).property⟩)
      have hb : includeSum D G b = a := by
        apply DFinsupp.ext
        intro i
        change DirectSum.map (includeGrade D G) b i = a i
        rw [DirectSum.map_apply]
        by_cases hi : i ∈ a.support
        · rw [DirectSum.mk_apply_of_mem hi]
          rfl
        · rw [DirectSum.mk_apply_of_notMem hi, map_zero,
            (DFinsupp.notMem_support_iff.mp hi)]
      refine ⟨b, Subtype.ext ?_⟩
      rw [← recompose_includeSum, hb]
      exact (DirectSum.decompose (restrictedGrade (R := R) G)).left_inv _
  exact
    { (inferInstance : SetLike.GradedMonoid (invariantGrade D G)),
      internal.chooseDecomposition with }

section BaseChange

variable [Module.Flat R S] [GradedAlgebra (invariantGrade D G)]

private abbrev tensorInvariantGrade (n : ℕ) := (invariantGrade D G n).baseChange S

private def gradedRecovery : tensorInvariantGrade D G →ₐᵍ[S] G :=
  GradedAlgHom.liftEquiv (invariantGrade D G) G
    { D.invariant.val with map_mem := fun h => h }

private theorem gradedRecovery_eq : (gradedRecovery D G).toAlgHom = D.effective.toAlgHom := by
  apply (AlgHom.liftEquiv R S D.invariant A).symm.injective
  ext b
  change gradedRecovery D G (1 ⊗ₜ[R] b) = D.effective (1 ⊗ₜ[R] b)
  rw [AffineAlgebraDescentDatum.effective_tmul]
  rfl

private theorem effective_mem_invariantGrade_aux (n : ℕ) (z : S ⊗[R] D.invariant) :
    D.effective z ∈ G n ↔ z ∈ tensorInvariantGrade D G n := by
  let e := gradedRecovery D G
  have he (w : S ⊗[R] D.invariant) : e w = D.effective w :=
    AlgHom.congr_fun (gradedRecovery_eq D G) w
  constructor
  · intro hz
    have hh : e z ∈ G n := (he z).symm ▸ hz
    have hp : e (DirectSum.decompose (tensorInvariantGrade D G) z n) =
        (DirectSum.decompose G (e z) n : G n) :=
      map_directSumDecompose (tensorInvariantGrade D G) G e
    rw [DirectSum.decompose_of_mem_same G hh, he, he] at hp
    rw [← D.effective.injective hp]
    exact (DirectSum.decompose (tensorInvariantGrade D G) z n).property
  · intro hz
    rw [← he]
    exact e.map_mem hz

end BaseChange

/-- The original algebra recovery preserves each degree in both
directions. Its proof uses the actual scalar-extension isomorphism. -/
theorem effective_mem_invariantGrade [Module.Flat R S]
    (hD : ∀ n ⦃a : A⦄, a ∈ G n → D.coaction a ∈ coverGrade (R := R) G n)
    (n : ℕ) (z : S ⊗[R] D.invariant) :
    D.effective z ∈ G n ↔ z ∈ (invariantGrade D G n).baseChange S := by
  let := invariantGradedAlgebra D G hD
  exact effective_mem_invariantGrade_aux D G n z

end WP.AlgebraicGeometry.AffineDescent.AffineAlgebraDescentDatum
