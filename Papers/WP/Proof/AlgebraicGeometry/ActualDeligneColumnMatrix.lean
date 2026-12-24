import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalLogPowers

/-! Coordinate matrices, composition and arbitrary scalar specialization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
    {A B C A' B' : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing A'] [CommRing B']
    [Algebra R B] [Algebra R C] [Algebra T B']
    {r s t : ℕ}

def Records (x : Fin r → A) (y : Fin s → B) (e : A →+* B)
    (M : Matrix (Fin s) (Fin r) R) : Prop :=
  ∀ j, e (x j) = ∑ i, M i j • y i

variable {x : Fin r → A} {y : Fin s → B} {z : Fin t → C}
    {e : A →+* B} {f : B →+* C} {M : Matrix (Fin s) (Fin r) R}

theorem exists_records (h : ∀ j, e (x j) ∈ Submodule.span R (Set.range y)) :
    ∃ N : Matrix (Fin s) (Fin r) R, Records x y e N := by
  rw [← Fintype.range_linearCombination] at h
  choose w hw using h
  refine ⟨Matrix.of fun i j => w j i,fun j => ?_⟩
  exact (hw j).symm

theorem Records.unique (h : Records x y e M) {N : Matrix (Fin s) (Fin r) R}
    (hN : Records x y e N) (hy : LinearIndependent R y) : M = N := by
  ext i j
  exact Fintype.linearIndependent_iffₛ.mp hy (fun k => M k j) (fun k => N k j)
    ((h j).symm.trans (hN j)) i

theorem Records.comp (h : Records x y e M) {N : Matrix (Fin t) (Fin s) R}
    (k : Records y z f N) (hf : ∀ c, f (algebraMap R B c) = algebraMap R C c) :
    Records x z (f.comp e) (N * M) := by
  intro j
  rw [RingHom.comp_apply, h j, map_sum]
  have he (i : Fin s) : f (y i) = ∑ l, N l i • z l := k i
  simp only [Algebra.smul_def, map_mul, hf, he, Matrix.mul_apply, map_sum, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

theorem Records.identity [Algebra R A] (x : Fin r → A) :
    Records x x (RingHom.id A) (1 : Matrix (Fin r) (Fin r) R) := by
  intro j
  simp [Matrix.one_apply, ite_smul]

theorem Records.specialize (h : Records x y e M)
    (a : R →+* T) (p : A →+* A') (q : B →+* B') (b : A' →+* B')
    (hq : ∀ c, q (algebraMap R B c) = algebraMap T B' (a c))
    (he : q.comp e = b.comp p) :
    Records (fun i => p (x i)) (fun j => q (y j)) b (M.map a) := by
  intro j
  have hx := RingHom.congr_fun he (x j)
  rw [RingHom.comp_apply, RingHom.comp_apply] at hx
  rw [← hx, h j, map_sum]
  simp only [Algebra.smul_def, map_mul, hq, Matrix.map_apply]

end WP.AlgebraicGeometry.MarkedCurves.Deligne
