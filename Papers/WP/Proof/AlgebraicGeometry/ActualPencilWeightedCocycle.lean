import Papers.WP.Proof.AlgebraicGeometry.ActualPencilWeightedTraceDimension

/-! The original weights detect exactly which basis changes give bounded tables. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {K ι : Type} [Field K]

variable [Fintype ι] {B : Type} [CommRing B] [Algebra K[X] B]
    {w : ι → ℕ} {b : Basis ι K[X] B}

local notation "τ" => Algebra.traceForm K[X] B

def ChangeFits (w : ι → ℕ) (b : Basis ι K[X] B) (n : ℕ) (f : Module.End K[X] B) : Prop :=
  ∀ i, Fits w b (n + w i) (f (b i))

def TableFits (w : ι → ℕ) (b : Basis ι K[X] B) (n : ℕ)
    (c : B →ₗ[K[X]] B →ₗ[K[X]] B) : Prop :=
  ∀ i j, Fits w b (n + w i + w j) (c (b i) (b j))

variable {n m : ℕ} {x y : B} {f : Module.End K[X] B}

omit [Fintype ι] in
theorem Fits.basis (w : ι → ℕ) (b : Basis ι K[X] B) (a : ι) :
    Fits w b (w a) (b a) := by
  classical
  intro k
  rw [b.repr_self, Finsupp.single_apply]
  split_ifs with he
  · subst k
    intro _
    simp
  exact Bound.zero _ _

omit [Fintype ι] in
theorem Fits.shift (hx : Fits w b n x) (he : n = m) : Fits w b m x := he ▸ hx

omit [Fintype ι] in
theorem Fits.add (hx : Fits w b n x) (hy : Fits w b n y) : Fits w b n (x + y) := by
  intro i
  rw [map_add, Finsupp.add_apply]
  exact (hx i).add (hy i)

omit [Fintype ι] in
theorem Fits.sub (hx : Fits w b n x) (hy : Fits w b n y) : Fits w b n (x - y) := by
  intro i
  rw [map_sub, Finsupp.sub_apply]
  exact (hx i).sub (hy i)

omit [Fintype ι] in
theorem Fits.divide {d : K[X]} (hd : d ≠ 0)
    (hx : Fits w b (d.natDegree + n) (d • x)) : Fits w b n x := by
  intro i hi
  have e := hx i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at e
  have h := e (mul_ne_zero hd hi)
  rw [natDegree_mul hd hi] at h
  omega

omit [Fintype ι] in
theorem ChangeFits.apply [Finite ι] (hf : ChangeFits w b n f) (hx : Fits w b m x) :
    Fits w b (n + m) (f x) := by
  let _ := Fintype.ofFinite ι
  intro j
  rw [← b.sum_repr x]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Bound.sum fun i => (hx i).mul (hf i j) (by omega)

omit [Fintype ι] in
theorem ChangeFits.trace [Finite ι] (hf : ChangeFits w b n f) :
    Bound n 0 (LinearMap.trace K[X] B f) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [LinearMap.trace_eq_matrix_trace K[X] b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact Bound.sum fun i => (hf i i).weaken (by omega)

namespace Weighted

variable (h : Weighted w b)
include h

theorem preserve (hf : ChangeFits w b n f) : TableFits w b n (coboundary f) := by
  intro i j
  rw [coboundary_apply]
  exact (((Fits.basis w b i).mul h (hf j)).shift (by omega) |>.add
    ((hf i).mul h (Fits.basis w b j))).sub ((hf.apply (h.product i j)).shift (by omega))

theorem contract_fits {c : B →ₗ[K[X]] B →ₗ[K[X]] B}
    (hc : TableFits w b n c) (i : ι) : FitsDual w b (n + w i) (contract c (b i)) := by
  intro j
  rw [contract_apply]
  have hh : ChangeFits w b (n + w i) (c (b i)) := hc i
  apply ChangeFits.trace (w := w) (b := b)
  intro k
  exact (hh.apply (h.product j k)).shift (by omega)

theorem detects (f : Module.End K[X] B) :
    TableFits w b n (coboundary f) ↔ ChangeFits w b n f := by
  refine ⟨?_, h.preserve⟩
  intro hc i
  apply h.reflect
  rw [← contract_coboundary]
  exact h.contract_fits hc i

end Weighted

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
