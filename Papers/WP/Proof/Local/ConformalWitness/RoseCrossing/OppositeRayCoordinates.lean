import Papers.WP.Proof.Local.ConformalWitness.RoseCrossing.ActualCrossing

/-! In genuine open surface coordinates, two linear branches on opposite
shores cross the horizontal seam even if their two slopes differ. -/

noncomputable section
set_option autoImplicit false

open Set Topology

namespace WP.V5.Local.ConformalWitness.RoseCrossing

open WP.V5.Local.ConformalWitness.IntersectionCandidate

private def rayHorizontal (m₀ m₁ y : ℝ) : ℝ :=
  m₀ * min y 0 + m₁ * max y 0

private theorem continuous_rayHorizontal (m₀ m₁ : ℝ) : Continuous (rayHorizontal m₀ m₁) :=
  (continuous_const.mul (continuous_id.min continuous_const)).add
    (continuous_const.mul (continuous_id.max continuous_const))

private def oppositeRayShear (m₀ m₁ : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1 - rayHorizontal m₀ m₁ p.2, p.2)
  invFun p := (p.1 + rayHorizontal m₀ m₁ p.2, p.2)
  left_inv _p := Prod.ext (sub_add_cancel _ _) rfl
  right_inv _p := Prod.ext (add_sub_cancel_right _ _) rfl
  continuous_toFun :=
    (continuous_fst.sub
      ((continuous_rayHorizontal m₀ m₁).comp continuous_snd)).prodMk continuous_snd
  continuous_invFun :=
    (continuous_fst.add
      ((continuous_rayHorizontal m₀ m₁).comp continuous_snd)).prodMk continuous_snd

private theorem opposite_rays_iff (m₀ m₁ : ℝ) (p : ℝ × ℝ) :
    ((p.2 ≤ 0 ∧ p.1 = m₀ * p.2) ∨ (0 ≤ p.2 ∧ p.1 = m₁ * p.2)) ↔
      (oppositeRayShear m₀ m₁ p).1 = 0 := by
  change _ ↔ p.1 - rayHorizontal m₀ m₁ p.2 = 0
  rw [sub_eq_zero]
  rcases lt_trichotomy p.2 0 with h | h | h
  · simp only [rayHorizontal, min_eq_left h.le, max_eq_right h.le, mul_zero, add_zero, h.le,
      true_and, h.not_ge, false_and, or_false]
  · simp only [rayHorizontal, h, min_self, max_self, mul_zero, add_zero, le_refl, true_and, or_self]
  · simp only [rayHorizontal, min_eq_right h.le, max_eq_left h.le, mul_zero, zero_add, h.le,
      true_and, h.not_ge, false_and, false_or]

/-- Exact local readout of a horizontal seam and both opposite linear
branches gives an actual transverse coordinate chart for the two traces. -/
theorem crossAt_of_opposite_linear_rays {X U : Type*} [TopologicalSpace X] [TopologicalSpace U]
    (F : U → X) (hF : IsOpenEmbedding F) (J : U → ℝ × ℝ) (hJ : IsOpenEmbedding J)
    (q : U) (hq : J q = (0, 0)) (C D : Set X) (m₀ m₁ : ℝ)
    (hC : ∀ u, F u ∈ C ↔ (J u).2 = 0)
    (hD : ∀ u, F u ∈ D ↔ ((J u).2 ≤ 0 ∧ (J u).1 = m₀ * (J u).2) ∨
      (0 ≤ (J u).2 ∧ (J u).1 = m₁ * (J u).2)) :
    CrossAt C D (F q) := by
  let S := oppositeRayShear m₀ m₁
  refine crossAt_of_open_coordinates F hF (S ∘ J) (S.isOpenEmbedding.comp hJ) q ?_
    C D fun u => ⟨hC u, (hD u).trans (opposite_rays_iff m₀ m₁ (J u))⟩
  change S (J q) = (0, 0)
  rw [hq]
  exact Prod.ext (by simp [S, oppositeRayShear, rayHorizontal]) rfl

end WP.V5.Local.ConformalWitness.RoseCrossing
