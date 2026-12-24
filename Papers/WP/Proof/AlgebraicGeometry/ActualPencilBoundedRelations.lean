import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! Finite tests for equality on a pencil chart. A polynomial identity of
degree at most n has a unique certificate with n lower-twist coefficients. -/

noncomputable section
set_option autoImplicit false

open Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R W V M : Type} [CommRing R] [AddCommGroup W] [Module R W]
    [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M] [Module R[X] M]
    (s t : W →ₗ[R] V) (f : V →ₗ[R] M)

/-- Evaluate the coefficient vector on the first chart, in increasing degree. -/
def actualPencilRead : (n : ℕ) → (Fin (n + 1) → V) → M
  | 0, v => f (v 0)
  | n + 1, v => f (v 0) + (X : R[X]) • actualPencilRead n (Fin.tail v)

/-- Equations involving only the two ground modules. Each step removes one
coefficient and prescribes the constant value of the remaining tail. -/
def actualPencilEquations : (n : ℕ) → (Fin (n + 1) → V) → V → (Fin n → W) → Prop
  | 0, v, a, _ => v 0 = a
  | n + 1, v, a, w =>
    v 0 + t (w 0) = a ∧ actualPencilEquations n (Fin.tail v) (s (w 0)) (Fin.tail w)

variable (ht : ∀ w, f (t w) = (X : R[X]) • f (s w))

include ht in
/-- Every solution of the finite equations gives the claimed equality
on the entire chart. -/
theorem actualPencilEquations_read (n : ℕ) (v : Fin (n + 1) → V) (a : V) (w : Fin n → W)
    (h : actualPencilEquations s t n v a w) : actualPencilRead f n v = f a := by
  induction n generalizing a with
  | zero =>
    change v 0 = a at h
    rw [actualPencilRead, h]
  | succ n ih =>
    rw [actualPencilEquations] at h
    rw [actualPencilRead, ih _ _ _ h.2, ← ht, ← map_add, h.1]

include ht in
/-- There is no need to quantify over unbounded polynomial witnesses.
The exact number of lower-twist unknowns depends only on the input degree. -/
theorem actualPencilRead_iff (hs : Function.Injective s) (hf : Function.Injective f)
    (hdiv : ∀ z : M, (X : R[X]) • z ∈ LinearMap.range f → ∃ w, f (s w) = z)
    (n : ℕ) (v : Fin (n + 1) → V) (a : V) :
    actualPencilRead f n v = f a ↔ ∃! w, actualPencilEquations s t n v a w := by
  constructor
  · induction n generalizing a with
    | zero =>
      intro h
      exact ⟨Fin.elim0, hf h, fun _ _ => Subsingleton.elim _ _⟩
    | succ n ih =>
      intro h
      rw [actualPencilRead] at h
      obtain ⟨x, hx⟩ := hdiv (actualPencilRead f n (Fin.tail v))
        ⟨a - v 0, by rw [map_sub, ← h, add_sub_cancel_left]⟩
      have hv : v 0 + t x = a := hf (by rw [map_add, ht, hx, h])
      obtain ⟨w, hw, hu⟩ := ih (Fin.tail v) (s x) hx.symm
      let w' : Fin (n + 1) → W := @Fin.cons n (fun _ => W) x w
      have h₀ : w' 0 = x := @Fin.cons_zero n (fun _ => W) x w
      have h₁ : Fin.tail w' = w := @Fin.tail_cons n (fun _ => W) x w
      refine ⟨w', ?_, ?_⟩
      · change v 0 + t (w' 0) = a ∧
          actualPencilEquations s t n (Fin.tail v) (s (w' 0)) (Fin.tail w')
        rw [h₀, h₁]
        exact ⟨hv, hw⟩
      · intro b hb
        rw [actualPencilEquations] at hb
        have hb' := actualPencilEquations_read s t f ht n _ _ _ hb.2
        have hb₀ : b 0 = x := hs (hf (hb'.symm.trans hx.symm))
        have hb₁ := hb.2
        rw [hb₀] at hb₁
        calc
          b = @Fin.cons n (fun _ => W) (b 0) (Fin.tail b) := (Fin.cons_self_tail b).symm
          _ = _ := by rw [hb₀, hu _ hb₁]
  · rintro ⟨w, hw, _⟩
    exact actualPencilEquations_read s t f ht n v a w hw

end WP.AlgebraicGeometry.MarkedCurves
