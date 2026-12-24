import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.DirectLimit

/-! Directed limits of flat modules are flat. -/

noncomputable section
set_option autoImplicit false

open TensorProduct

namespace WP.AlgebraicGeometry

/-- A directed system of flat modules has a flat direct limit, including
when its transition maps are not injective. -/
theorem moduleFlat_directLimit {R ι : Type} [CommRing R] [DecidableEq ι] [Preorder ι]
    [Nonempty ι] [IsDirectedOrder ι] {G : ι → Type}
    [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    (f : ∀ i j, i ≤ j → G i →ₗ[R] G j)
    [DirectedSystem G (f · · ·)] (hFlat : ∀ i, Module.Flat R (G i)) :
    Module.Flat R (Module.DirectLimit G f) := by
  apply Module.Flat.iff_rTensor_preserves_injective_linearMap.mpr
  intro N P _ _ _ _ a ha x y hab
  let D := Module.DirectLimit G f
  let n (i j : ι) (h : i ≤ j) := (f i j h).lTensor N
  let p (i j : ι) (h : i ≤ j) := (f i j h).lTensor P
  let e := directLimitRight f N
  let e' := directLimitRight f P
  have hMap (i : ι) (z : N ⊗[R] G i) :
      e' (a.rTensor D (e.symm (Module.DirectLimit.of R ι _ n i z))) =
        Module.DirectLimit.of R ι _ p i (a.rTensor (G i) z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [D, e, e', n, p]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨i, v, w, hv, hw⟩ := Module.DirectLimit.exists_of₂ (e x) (e y)
  have h := congrArg e' hab
  rw [← e.symm_apply_apply x, ← e.symm_apply_apply y, ← hv, ← hw, hMap, hMap] at h
  obtain ⟨j, hij, hEq⟩ := Module.DirectLimit.exists_eq_of_of_eq h
  have hComm (z : N ⊗[R] G i) :
      p i j hij (a.rTensor (G i) z) = a.rTensor (G j) (n i j hij z) := by
    change ((f i j hij).lTensor P ∘ₗ a.rTensor (G i)) z =
      (a.rTensor (G j) ∘ₗ (f i j hij).lTensor N) z
    rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  rw [hComm, hComm] at hEq
  let _ : Module.Flat R (G j) := hFlat j
  have hSame : n i j hij v = n i j hij w :=
    Module.Flat.rTensor_preserves_injective_linearMap a ha hEq
  apply e.injective
  rw [← hv, ← hw]
  change Module.DirectLimit.of R ι _ n i v = Module.DirectLimit.of R ι _ n i w
  calc
    _ = Module.DirectLimit.of R ι _ n j (n i j hij v) :=
      (Module.DirectLimit.of_f (R := R) (f := n) (hij := hij) (x := v)).symm
    _ = Module.DirectLimit.of R ι _ n j (n i j hij w) := congrArg _ hSame
    _ = _ := Module.DirectLimit.of_f (R := R) (f := n) (hij := hij) (x := w)

end WP.AlgebraicGeometry
