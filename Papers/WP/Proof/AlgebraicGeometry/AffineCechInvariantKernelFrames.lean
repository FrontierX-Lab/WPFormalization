import Papers.WP.Proof.AlgebraicGeometry.AffineCechInvariantKernelBaseChange
import Mathlib.Algebra.Module.Submodule.Equiv

/-! A change of the actual affine line frame acts by literal
multiplication on the invariant sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

local notation "P" => B ⊗[A] B
private abbrev first : B →ₐ[A] P := Algebra.TensorProduct.includeLeft (R := A) (S := A)
private abbrev last : B →ₐ[A] P := Algebra.TensorProduct.includeRight (R := A)

/-- The twisted two-map difference transforms by the second pullback
of the actual frame multiplier. -/
theorem affineCechInvariantDifference_changeFrame (u v : Pˣ) (w : Bˣ)
    (h : (u : P) * last (w : B) = first (w : B) * (v : P)) (b : B) :
    affineCechInvariantDifference v (b * w) =
      affineCechInvariantDifference u b * last (w : B) := by
  change first (b * w) * (v : P) - last (b * w) =
    (first b * (u : P) - last b) * last (w : B)
  rw [map_mul, map_mul, mul_assoc, ← h, ← mul_assoc, sub_mul]

/-- A compatible actual frame change is multiplication on the literal
modules of invariant sections. -/
def affineCechInvariantKernel_changeFrame (u v : Pˣ) (w : Bˣ)
    (h : (u : P) * last (w : B) = first (w : B) * (v : P)) :
    LinearMap.ker (affineCechInvariantDifference u) ≃ₗ[A]
      LinearMap.ker (affineCechInvariantDifference v) := by
  let e := (w.mulRightLinearEquiv B).restrictScalars A
  have he (b : B) : e b = b * w := rfl
  have hKer : (LinearMap.ker (affineCechInvariantDifference u)).map e.toLinearMap =
      LinearMap.ker (affineCechInvariantDifference v) := by
    ext b
    rw [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change affineCechInvariantDifference v (e x) = 0
      rw [he, affineCechInvariantDifference_changeFrame u v w h, LinearMap.mem_ker.mp hx, zero_mul]
    · intro hb
      refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
      have h₀ : affineCechInvariantDifference u (e.symm b) * last (w : B) = 0 := by
        rw [← affineCechInvariantDifference_changeFrame u v w h, ← he, LinearEquiv.apply_symm_apply, hb]
      have h₁ : last (A := A) (w : B) * last (↑w⁻¹ : B) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [LinearMap.mem_ker, ← mul_one (affineCechInvariantDifference u (e.symm b)), ← h₁,
        ← mul_assoc, h₀, zero_mul]
  exact e.ofSubmodules _ _ hKer

/-- The frame multiplier acts by the original ring multiplication on sections. -/
theorem affineCechInvariantKernel_changeFrame_apply (u v : Pˣ) (w : Bˣ)
    (h : (u : P) * last (w : B) = first (w : B) * (v : P))
    (b : LinearMap.ker (affineCechInvariantDifference u)) :
    (affineCechInvariantKernel_changeFrame u v w h b : B) = (b : B) * (w : B) := rfl

/-- The two consecutive changes of actual frames equal their product
on the same original invariant line. -/
theorem affineCechInvariantKernel_changeFrame_trans (u v v' : Pˣ) (w w' : Bˣ)
    (h : (u : P) * last (w : B) = first (w : B) * (v : P))
    (h' : (v : P) * last (w' : B) = first (w' : B) * (v' : P))
    (hcomp : (u : P) * last (↑(w * w') : B) = first (↑(w * w') : B) * (v' : P)) :
    affineCechInvariantKernel_changeFrame u v w h ≪≫ₗ
      affineCechInvariantKernel_changeFrame v v' w' h' =
        affineCechInvariantKernel_changeFrame u v' (w * w') hcomp := by
  ext b
  change ((b : B) * (w : B)) * (w' : B) = (b : B) * ((w : B) * (w' : B))
  exact mul_assoc _ _ _

end WP.AlgebraicGeometry
