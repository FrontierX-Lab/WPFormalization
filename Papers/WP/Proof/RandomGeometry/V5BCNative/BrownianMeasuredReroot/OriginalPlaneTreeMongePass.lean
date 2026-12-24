import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMongeEqual

/-! The chain of first records has an explicit cumulative signed edge count. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}

def levelFlag (x u : ℤ) : ℝ := if x < u then 1 else 0

open _root_.Classical in
def chargeAt (c : FiniteLabelledContour V n) (x : ℤ) (i : Fin n) : ℝ :=
  if first c i then levelFlag x (z c i) else 0

theorem chargeAt_step (hi : first c i) (ht : c.target i = some j) (a : Fin n) :
    chargeAt c (z c j) a - chargeAt c (z c i) a = if a = i then 1 else 0 := by
  have he := target_level ht
  by_cases ha : a = i
  · subst a
    simp [chargeAt, hi, levelFlag, show z c j < z c i by omega]
  rw [ite_eq_right ha]
  by_cases hf : first c a
  · have hx : z c a ≠ z c i := fun h => ha (first_unique hf hi h)
    have hy : z c j < z c a ↔ z c i < z c a := by omega
    simp [chargeAt, hf, levelFlag, hy]
  simp [chargeAt, hf]

theorem first_steps {i : Fin n} (hi : first c i) (hj : first c j) (he : z c j ≤ z c i) :
    ∃ r, Route c r (vertex c i) (vertex c j) ∧ plain c r ∧
      (r.length : ℤ) = z c i - z c j ∧
      ∀ d, current r (d, false) = chargeAt c (z c j) d - chargeAt c (z c i) d := by
  rcases he.eq_or_lt with hx | hx
  · obtain rfl := first_unique hj hi hx
    exact ⟨[], by rw [Route], plain.nil _, by simp, by simp [current]⟩
  obtain ⟨k, ht⟩ := target_exists_of_lower hx
  have hv := target_level ht
  have hk := target_first hi ht
  obtain ⟨r, hr, hp, hl, hf⟩ := first_steps hk.2 hj (by omega)
  refine ⟨(i, false) :: r, prepend_target ht hr, hp.cons ht hk.1, ?_, ?_⟩
  · rw [List.length_cons, Nat.cast_add, Nat.cast_one, hl]
    omega
  intro d
  simp only [current, hf, dartFlip, Equiv.coe_fn_mk, Prod.mk.injEq, and_true,
    Bool.not_false, Bool.false_eq_true, and_false, ↓reduceIte, sub_zero]
  have hg := chargeAt_step hi ht d
  linarith only [hg]
termination_by n - i.val
decreasing_by omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
