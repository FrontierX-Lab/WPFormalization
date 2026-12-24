import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePoleSectionCoordinates

/-! Solving the exact pencil recurrence using the bounded difference equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.BoundedPole

open PencilLift

namespace SimpleChart

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
    (C : SimpleChart q)

private theorem split {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (l : A →+* D) (r : B →+* D) (t p : A) (f : B)
    (ht : IsUnit (l t)) (hp : IsCoprime t p) (hf : l p = l t * r f)
    (k : ℕ) (hd : ∀ z : D, ∃ a b, l t ^ k * r b - l a = z)
    (u : A) (v : B) (hu : l u = l t ^ (k + 1 + 1) * r v) :
    ∃ (a : A) (b : B) (c : A) (e : B), l a = l t ^ (k + 1) * r b ∧
      l c = l t ^ (k + 1) * r e ∧ a * t + c * p = u ∧ b * 1 + e * f = v := by
  obtain ⟨a₀,c₀,h₀⟩ := hp
  obtain ⟨z,hz⟩ := (show l t ∣ l (u * c₀) from ht.dvd)
  obtain ⟨x,e,he⟩ := hd z
  let a := u * a₀ - x * p
  let c := u * c₀ + t * x
  have hc : l c = l t ^ (k + 1) * r e := by
    dsimp only [c]
    rw [map_add, map_mul l t x, hz, ← he, pow_succ]
    ring
  have h : a * t + c * p = u := by
    dsimp only [a,c]
    linear_combination u * h₀
  refine ⟨a, v - e * f, c, e, ?_, hc, h, by ring⟩
  have h' := congrArg l h
  rw [map_add, map_mul, map_mul, hc, hf, hu, pow_succ _ (k + 1)] at h'
  apply ht.mul_right_cancel
  rw [map_sub r, map_mul r]
  linear_combination h'

local notation "L" => actualZariskiLinePowerSections C.opens
local notation "mul" => actualZariskiLinePowerSections_mul C.opens

variable {d k : ℕ}

private theorem read_mul (x : L (C.transition d) k) (y : L (C.transition d) 1)
    (i : Bool) : C.read (mul (C.transition d) x y) i = C.read x i * C.read y i := by
  exact map_mul (actualPoleRestrict
    (show C.opens i ≤ ⊤ ⊓ C.opens i from le_inf le_top le_rfl)).hom (x.val i) (y.val i)

private theorem read_add (x y : L (C.transition d) k) (i : Bool) :
    C.read (x + y) i = C.read x i + C.read y i := by
  exact map_add (actualPoleRestrict
    (show C.opens i ≤ ⊤ ⊓ C.opens i from le_inf le_top le_rfl)).hom (x.val i) (y.val i)

set_option maxHeartbeats 1300000 in
-- Express both the overlap equations and the pencil products in the same two trivializations.
/-- Positive difference in degree k forces the pencil recurrence in degree k+2. -/
theorem recurrence (s t : L (C.transition d) 1)
    (hs₀ : C.read s false = C.t ^ d) (hs₁ : C.read s true = 1)
    (ht : IsCoprime (C.t ^ d) (C.read t false)) (hd : Difference C.t C.V (d * k))
    (w : L (C.transition d) (k + 1 + 1)) :
    ∃ x y : L (C.transition d) (k + 1),
      mul (C.transition d) x s + mul (C.transition d) y t = w := by
  have hf := C.read_match t
  have hw := C.read_match w
  unfold Matches at hf hw
  rw [mul_one] at hf
  rw [pow_mul] at hw
  have hv : ∀ z : Γ(X, C.U ⊓ C.V), ∃ a b,
      left C.U C.V (C.t ^ d) ^ k * right C.U C.V b - left C.U C.V a = z := by
    intro z
    rw [map_pow, ← pow_mul]
    exact hd z
  rw [← map_pow] at hf hw
  obtain ⟨a,b,c,e,h₁,h₂,h₃,h₄⟩ := split (left C.U C.V) (right C.U C.V) (C.t ^ d)
    (C.read t false) (C.read t true) (by rw [map_pow]; exact C.unit.pow d) ht hf k hv
    (C.read w false) (C.read w true) hw
  rw [map_pow, ← pow_mul] at h₁ h₂
  have ha : Matches C.t (d * (k + 1)) a b := h₁
  have hc : Matches C.t (d * (k + 1)) c e := h₂
  obtain ⟨ha₁,ha₂⟩ := C.read_sectionOf a b ha
  obtain ⟨hc₁,hc₂⟩ := C.read_sectionOf c e hc
  refine ⟨C.sectionOf a b ha, C.sectionOf c e hc, C.read_ext ?_ ?_⟩
  · rw [read_add, read_mul, read_mul, ha₁, hc₁, hs₀]
    exact h₃
  · rw [read_add, read_mul, read_mul, ha₂, hc₂, hs₁]
    exact h₄

end SimpleChart

end WP.AlgebraicGeometry.MarkedCurves.BoundedPole
