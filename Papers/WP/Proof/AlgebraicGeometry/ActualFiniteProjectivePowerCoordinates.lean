import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Matrix.Mul

/-! A split finite presentation controls all its test-ring relations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct

namespace WP.AlgebraicGeometry

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

private theorem splitFamily (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ∃ (r : ℕ) (u : Fin r → M) (v : Fin r → M →ₗ[R] R),
      ∀ x, ∑ i, v i x • u i = x := by
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  refine ⟨r, fun i => f (Pi.single i 1), fun i => (LinearMap.proj i).comp g, ?_⟩
  intro x
  change (∑ i, g x i • f (Pi.single i 1)) = x
  calc
    _ = f (∑ i, Pi.single i (g x i)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
    _ = x := by rw [Finset.univ_sum_single]; exact DFunLike.congr_fun hg x

variable {r : ℕ} (u : Fin r → M) (v : Fin r → M →ₗ[R] R)
    (h : ∀ x, ∑ i, v i x • u i = x)

private abbrev E : Matrix (Fin r) (Fin r) R := Matrix.of (fun i j => v i (u j))

include h in
private theorem idempotent : E u v * E u v = E u v := by
  ext i j
  rw [Matrix.mul_apply]
  calc
    _ = v i (∑ k, v k (u j) • u k) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      change v i (u k) * v k (u j) = _
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = E u v i j := congrArg (v i) (h (u j))

variable (T : Type) [CommRing T] [Algebra R T]

private abbrev liftCol (i : Fin r) : T ⊗[R] M := 1 ⊗ₜ[R] u i
private def row (i : Fin r) : T ⊗[R] M →ₗ[T] T :=
  (AlgebraTensorModule.rid R T T).toLinearMap.comp ((v i).baseChange T)

private theorem rowCol (i j : Fin r) :
    row v T i (liftCol (R := R) u T j) = algebraMap R T (v i (u j)) := by
  change (v i (u j)) • (1 : T) = _
  rw [Algebra.smul_def, mul_one]

include h in
private theorem expand (x : T ⊗[R] M) :
    ∑ i, row v T i x • liftCol (R := R) u T i = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, add_smul, Finset.sum_add_distrib, hx, hy]
  | tmul t x =>
    calc
      _ = ∑ i, t ⊗ₜ[R] (v i x • u i) := by
        apply Finset.sum_congr rfl
        intro i _
        change (v i x • t) • ((1 : T) ⊗ₜ[R] u i) = _
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul]
      _ = _ := by rw [← TensorProduct.tmul_sum, h]

private theorem spans {K N : Type} [CommRing K] [AddCommGroup N] [Module K N]
    (w : Fin r → N) (δ : Fin r → N →ₗ[K] K) (he : ∀ x, ∑ i, δ i x • w i = x) :
    Submodule.span K (Set.range w) = ⊤ := by
  apply top_unique
  intro x _
  rw [← he x]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self i))

include h in
private theorem relation (c : Fin r → T) :
    (∑ i, c i • liftCol (R := R) u T i) = 0 ↔
      ((E u v).map (algebraMap R T)).mulVec c = 0 := by
  let x := ∑ i, c i • liftCol (R := R) u T i
  have he (i : Fin r) : row v T i x = ((E u v).map (algebraMap R T)).mulVec c i := by
    rw [Matrix.mulVec_apply_eq_sum]
    unfold x
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, rowCol, smul_eq_mul]
    exact mul_comm _ _
  change x = 0 ↔ _
  constructor
  · intro hx
    funext i
    exact (he i).symm.trans ((congrArg (row v T i) hx).trans (map_zero _))
  · intro hx
    have hzero (i) : row v T i x = 0 := (he i).trans (congrFun hx i)
    exact (expand u v h T x).symm.trans (by simp only [hzero, zero_smul, Finset.sum_const_zero])

/-- The columns of a finite projective module have a single relation matrix that
remains valid on every scalar extension. No flatness of the scalar map is needed. -/
theorem exists_actualFiniteProjectivePowerCoordinates (R M : Type) [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    ∃ (r : ℕ) (u : Fin r → M) (P : Matrix (Fin r) (Fin r) R),
      P * P = P ∧ Submodule.span R (Set.range u) = ⊤ ∧
      ∀ (S : Type) [CommRing S] [Algebra R S],
        let w := fun i => (1 : S) ⊗ₜ[R] u i
        Submodule.span S (Set.range w) = ⊤ ∧
          ∀ c : Fin r → S, (∑ i, c i • w i) = 0 ↔ (P.map (algebraMap R S)).mulVec c = 0 := by
  obtain ⟨n, w, δ, he⟩ := splitFamily R M
  refine ⟨n, w, E w δ, idempotent w δ he, spans w δ he, ?_⟩
  intro S _ _
  exact ⟨spans _ (row δ S) (expand w δ he S), relation w δ he S⟩

/-- Transport the exact column relations through an injective realization of a
module as a specified homogeneous component of an ambient module. -/
theorem actualFiniteProjectivePowerCoordinates_image {N : Type} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Injective f) (D : Submodule R N) (hd : f.range = D)
    (w : Fin r → M) (hw : Submodule.span R (Set.range w) = ⊤)
    (z : Fin r → N) (hz : ∀ i, z i = f (w i)) :
    (∀ i, z i ∈ D) ∧ Submodule.span R (Set.range z) = D ∧
      ∀ c : Fin r → R, (∑ i, c i • z i) = 0 ↔ (∑ i, c i • w i) = 0 := by
  have hzw : z = f ∘ w := funext hz
  rw [hzw, ← hd]
  refine ⟨fun i => ⟨w i, rfl⟩, ?_, ?_⟩
  · rw [Set.range_comp, ← Submodule.map_span, hw, Submodule.map_top]
  · intro c
    have hc : f (∑ i, c i • w i) = ∑ i, c i • (f ∘ w) i := by
      simp only [map_sum, map_smul, Function.comp_apply]
    rw [← hc]
    exact ⟨fun h => hf (h.trans (map_zero f).symm), fun h => by rw [h, map_zero]⟩

end WP.AlgebraicGeometry
