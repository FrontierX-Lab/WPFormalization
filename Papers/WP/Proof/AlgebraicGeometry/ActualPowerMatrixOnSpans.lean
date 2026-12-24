import Papers.WP.Proof.AlgebraicGeometry.ActualPowerMatrixCoordinateRing
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! An equivalence of section algebras on two free homogeneous pieces
gives a point of the original matrix parameter space. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    {r s : ℕ} (u : Fin r → A) (v : Fin s → B)

private theorem inverse_of_expansions (e : A ≃ₐ[R] B) (hv : LinearIndependent R v)
    (X : Matrix (Fin s) (Fin r) R) (Y : Matrix (Fin r) (Fin s) R)
    (hX : ∀ i, ∑ k, X k i • v k = e (u i))
    (hY : ∀ k, ∑ i, Y i k • u i = e.symm (v k)) :
    X * Y = 1 := by
  have h (j : Fin s) : ∑ k, (X * Y) k j • v k = v j := by
    calc
      _ = ∑ i, Y i j • ∑ k, X k i • v k := by
        simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun k _ => by rw [mul_comm]
      _ = e (∑ i, Y i j • u i) := by simp only [hX, map_sum, map_smul]
      _ = v j := by rw [hY, e.apply_symm_apply]
  apply Matrix.ext
  intro i j
  refine Fintype.linearIndependent_iffₛ.mp hv (fun k => (X * Y) k j)
    (fun k => (1 : Matrix (Fin s) (Fin s) R) k j) ?_ i
  rw [h]
  simp [Matrix.one_apply]

/-- Express an actual algebra equivalence and its inverse on the two
linear systems. The ground of the parameter space is allowed to be
smaller than the current test algebra. -/
theorem exists_actualPowerMatrixPoint_of_spans (S : Type) [CommRing S] [Algebra S R]
    (e : A ≃ₐ[R] B) (hu : LinearIndependent R u) (hv : LinearIndependent R v)
    (hf : ∀ i, e (u i) ∈ Submodule.span R (Set.range v))
    (hb : ∀ i, e.symm (v i) ∈ Submodule.span R (Set.range u)) :
    ∃ f : actualPowerMatrixCoordinateRing S r s →ₐ[S] R,
      let p := (actualPowerMatrixCoordinateRing_points S r s f).val
      (∀ i, e (u i) = ∑ j, algebraMap R B (p.1 j i) * v j) ∧
      (∀ j, e.symm (v j) = ∑ i, algebraMap R A (p.2 i j) * u i) := by
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun R).mp (hf i)
  choose b hB using fun i => (Submodule.mem_span_range_iff_exists_fun R).mp (hb i)
  let X : Matrix (Fin s) (Fin r) R := Matrix.of fun j i => a i j
  let Y : Matrix (Fin r) (Fin s) R := Matrix.of fun i j => b j i
  have h₁ : X * Y = 1 := inverse_of_expansions u v e hv X Y ha hB
  have h₂ : Y * X = 1 := inverse_of_expansions v u e.symm hu Y X hB ha
  let E := actualPowerMatrixCoordinateRing_points (T := R) S r s
  refine ⟨E.symm ⟨(X, Y), h₁, h₂⟩, ?_⟩
  dsimp only
  rw [E.apply_symm_apply]
  constructor
  · intro i
    simpa only [X, Matrix.of_apply, Algebra.smul_def] using (ha i).symm
  · intro j
    simpa only [Y, Matrix.of_apply, Algebra.smul_def] using (hB j).symm

end WP.AlgebraicGeometry.MarkedCurves
