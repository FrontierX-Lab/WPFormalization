import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFourTransform
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointKMZRecursion

/-! String and dilaton on the mixed monomial with pulled-back log class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory

open Forget.Descent WP.External.TopPairing
open Collision (prepend lower stable_succ string_algebra dilaton_algebra)


variable {n : ℕ} {B C : Type} [CommRing B] [CommRing C]

def mixedPull (p m : ℕ) (d : Fin n → ℕ) : AtlasUnion.Test (n + 1) :=
  fun _ _ k z => (k - z 0) ^ m * FullInclusion.product z (prepend p d)

theorem mixedPull_natural (p m : ℕ) (d : Fin n → ℕ) :
    AtlasUnion.Natural (mixedPull p m d) := by
  intro A B _ _ f k x
  simp only [mixedPull,FullInclusion.product,map_mul,map_sub,map_pow,map_prod]

def weightedPair (I : B →+ ℝ) (w : B) : B →+ ℝ where
  toFun x := I (w * x)
  map_zero' := by simp
  map_add' _ _ := by rw [mul_add,map_add]

variable (f : B →+* C) (x : Fin n → B) (e : Fin n → C)
  (hd : ∀ i j, i ≠ j → e i * e j = 0) (d : Fin n → ℕ) (y : Fin (n + 1) → C)
  (h₁ : ∀ i : Fin n, y i.succ = f (x i) + e i)
  (h₂ : ∀ i : Fin n, e i * y i.succ = 0)
  (I : B →+ ℝ) (J : C →+ ℝ) (k : B) (l : C) (h : l = f k + y 0) (m : ℕ)

include hd h₁ h₂ h

theorem mixedPull_string (h₀ : ∀ a, J (f a) = 0)
    (he : ∀ i a, J (e i * f a) = I a) :
    J (mixedPull 0 m d C l y) =
      ∑ i, if d i = 0 then 0 else I (AtlasUnion.monomial m (lower d i) B k x) := by
  rw [mixedPull,h,add_sub_cancel_right,← map_pow]
  refine string_algebra f x e hd d y h₁ h₂ (weightedPair I (k ^ m))
    (weightedPair J (f (k ^ m))) ?_ ?_
  · intro a
    exact (congrArg J (f.map_mul _ a).symm).trans (h₀ _)
  intro i a
  change J (f (k ^ m) * (e i * f a)) = I (k ^ m * a)
  rw [mul_left_comm,← map_mul,he]

theorem mixedPull_dilaton (h₃ : ∀ i, y 0 * e i = 0)
    (c : ℝ) (hc : ∀ a, J (y 0 * f a) = c * I a) :
    J (mixedPull 1 m d C l y) = c * I (AtlasUnion.monomial m d B k x) := by
  rw [mixedPull,h,add_sub_cancel_right,← map_pow]
  refine dilaton_algebra f x e hd d y h₁ h₂ (weightedPair I (k ^ m))
    (weightedPair J (f (k ^ m))) h₃ c ?_
  intro a
  change J (f (k ^ m) * (y 0 * f a)) = c * I (k ^ m * a)
  rw [mul_left_comm,← map_mul,hc]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
