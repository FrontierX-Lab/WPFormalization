import Papers.WP.Proof.AlgebraicGeometry.ActualAffineClosedPointEvaluation
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Simultaneous interpolation of exact ground values at the actual
distinct closed points of a genuine affine open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A ground-algebra evaluation to its own field is determined by the
original kernel ideal. -/
theorem actualGroundEvaluation_eq_of_ker_eq {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (f g : R →ₐ[K] K) (h : RingHom.ker f.toRingHom = RingHom.ker g.toRingHom) :
    f = g := by
  ext x
  have hx : x - algebraMap K R (f x) ∈ RingHom.ker f.toRingHom := by
    change f (x - algebraMap K R (f x)) = 0
    rw [map_sub, AlgHom.commutes]
    exact sub_self _
  rw [h, RingHom.mem_ker] at hx
  change g (x - algebraMap K R (f x)) = 0 at hx
  rw [map_sub, AlgHom.commutes, sub_eq_zero] at hx
  exact hx.symm

/-- The exact ground evaluations at a finite family of pairwise
different maximal ideals admit simultaneous interpolation. -/
theorem actualFiniteGroundEvaluations_exists_preimage
    {K R : Type} [Field K] [CommRing R] [Algebra K R] {ι : Type} [Finite ι]
    (ε : ι → R →ₐ[K] K) (hi : Function.Injective (fun i => RingHom.ker (ε i).toRingHom))
    (w : ι → K) : ∃ a : R, ∀ i, ε i a = w i := by
  let I (i : ι) := RingHom.ker (ε i).toRingHom
  have hMax (i : ι) : (I i).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (ε i).toRingHom
      (fun k => ⟨algebraMap K R k, (ε i).commutes k⟩)
  have hPair : Pairwise (fun i j => IsCoprime (I i) (I j)) := by
    intro i j hij
    let _ : (I i).IsMaximal := hMax i
    let _ : (I j).IsMaximal := hMax j
    exact Ideal.isCoprime_of_isMaximal (hi.ne hij)
  obtain ⟨a, ha⟩ := Ideal.exists_forall_sub_mem_ideal hPair (fun i => algebraMap K R (w i))
  refine ⟨a, fun i => ?_⟩
  have h := ha i
  change (ε i).toRingHom (a - algebraMap K R (w i)) = 0 at h
  change ε i (a - algebraMap K R (w i)) = 0 at h
  rwa [map_sub, AlgHom.commutes, sub_eq_zero] at h

/-- Prescribed ground values at finitely many distinct original closed
points are attained by one actual regular function on their original
affine open. Each evaluation retains the exact original maximal ideal. -/
theorem exists_actualAffineClosedPointEvaluation_interpolation
    {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q] {V : X.Opens} (hV : IsAffineOpen V)
    {ι : Type} [Finite ι] (x : ι → V.toScheme) (hx : Function.Injective x)
    (hClosed : ∀ i, IsClosed ({V.ι (x i)} : Set X)) (w : ι → K) :
    letI := actualOpenGroundAlgebra q V
    ∃ (a : Γ(X, V)) (ε : ι → Γ(X, V) →ₐ[K] K),
      (∀ i, RingHom.ker (ε i).toRingHom = (hV.isoSpec.hom (x i)).asIdeal) ∧
        ∀ i, ε i a = w i := by
  let _ : Algebra K Γ(X, V) := actualOpenGroundAlgebra q V
  choose ε hε using fun i => exists_actualAffineClosedPointEvaluation q V hV (x i) (hClosed i)
  have hInj : Function.Injective (fun i => RingHom.ker (ε i).toRingHom) := by
    intro i j h
    change RingHom.ker (ε i).toRingHom = RingHom.ker (ε j).toRingHom at h
    rw [hε i, hε j] at h
    exact hx (hV.isoSpec.hom.isOpenEmbedding.injective (PrimeSpectrum.ext h))
  obtain ⟨a, ha⟩ := actualFiniteGroundEvaluations_exists_preimage ε hInj w
  exact ⟨a, ε, hε, ha⟩

end WP.AlgebraicGeometry.MarkedCurves
