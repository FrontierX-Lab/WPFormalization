import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.Chain

/-! A short actual contour chain can be realized in a smaller time set
when its reachable vertices stay in the set and its label legs agree there. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped ENNReal

namespace WP.V5.Brownian.TangentCoding

variable {A : Type*} {R : A → A → Prop} {cost : A → A → ℝ≥0∞}

theorem codeChain_weight_ne_top (hFin : ∀ x y, cost x y ≠ ⊤) {x y : A} {w : ℝ≥0∞}
    (h : CodeChain R cost x y w) : w ≠ ⊤ := by
  induction h with
  | nil => exact ENNReal.zero_ne_top
  | sameTreePoint => exact ENNReal.zero_ne_top
  | labelLeg x y => exact hFin x y
  | concat _ _ h₁ h₂ => exact ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩
  | reverse _ h => exact h

private theorem prefix_dist_le_codeChain (hFin : ∀ x y, cost x y ≠ ⊤) (origin : A)
    {x y : A} {w : ℝ≥0∞} (h : CodeChain R cost x y w) :
    dist (codeProjection R cost hFin origin) (codeProjection R cost hFin y) ≤
      dist (codeProjection R cost hFin origin) (codeProjection R cost hFin x) + w.toReal :=
  (dist_triangle (codeProjection R cost hFin origin) (codeProjection R cost hFin x)
    (codeProjection R cost hFin y)).trans
    (add_le_add le_rfl (ENNReal.toReal_mono (codeChain_weight_ne_top hFin h) (chainEDistance_le R cost h)))

/-- Short original chains can be transported without changing their total weight. -/
theorem shortCodeChain_restrict (hFin : ∀ x y, cost x y ≠ ⊤) (origin : A) (cutoff : ℝ)
    {B : Type*} {S : B → B → Prop} {costB : B → B → ℝ≥0∞}
    {inside : A → Prop} (f : ∀ x : A, inside x → B)
    (hWithin : ∀ x, dist (codeProjection R cost hFin origin) (codeProjection R cost hFin x) < cutoff → inside x)
    (hTree : ∀ x y (hx : inside x) (hy : inside y), R x y → S (f x hx) (f y hy))
    (hLeg : ∀ x y (hx : inside x) (hy : inside y),
      dist (codeProjection R cost hFin origin) (codeProjection R cost hFin x) < cutoff →
      dist (codeProjection R cost hFin origin) (codeProjection R cost hFin y) < cutoff →
      (cost x y).toReal < cutoff → cost x y = costB (f x hx) (f y hy))
    {x y : A} {w : ℝ≥0∞} (hChain : CodeChain R cost x y w)
    (hNear : dist (codeProjection R cost hFin origin) (codeProjection R cost hFin x) + w.toReal < cutoff ∨
      dist (codeProjection R cost hFin origin) (codeProjection R cost hFin y) + w.toReal < cutoff)
    (hx : inside x) (hy : inside y) : CodeChain S costB (f x hx) (f y hy) w := by
  let D := fun x => dist (codeProjection R cost hFin origin) (codeProjection R cost hFin x)
  change D x + w.toReal < cutoff ∨ D y + w.toReal < cutoff at hNear
  induction hChain with
  | nil => exact CodeChain.nil _
  | sameTreePoint h => exact CodeChain.sameTreePoint (hTree _ _ hx hy h)
  | labelLeg x y =>
    have hLabel : CodeChain R cost x y (cost x y) := CodeChain.labelLeg x y
    have hEnds : D x < cutoff ∧ D y < cutoff := by
      rcases hNear with h | h
      · exact ⟨by linarith only [h, ENNReal.toReal_nonneg (a := cost x y)],
          (prefix_dist_le_codeChain hFin origin hLabel).trans_lt h⟩
      · exact ⟨(prefix_dist_le_codeChain hFin origin (CodeChain.reverse hLabel)).trans_lt h,
          by linarith only [h, ENNReal.toReal_nonneg (a := cost x y)]⟩
    have hWeight : (cost x y).toReal < cutoff := by
      have hx0 : 0 ≤ D x := dist_nonneg
      have hy0 : 0 ≤ D y := dist_nonneg
      rcases hNear with h | h <;> linarith only [h, hx0, hy0]
    rw [hLeg x y hx hy hEnds.1 hEnds.2 hWeight]
    exact CodeChain.labelLeg _ _
  | @concat x mid y w₁ w₂ h₁ h₂ ih₁ ih₂ =>
    rw [ENNReal.toReal_add (codeChain_weight_ne_top hFin h₁) (codeChain_weight_ne_top hFin h₂)] at hNear
    rcases hNear with h | h
    · have hStart : D x + w₁.toReal < cutoff := by linarith only [h, ENNReal.toReal_nonneg (a := w₂)]
      have hPrefix : D mid ≤ D x + w₁.toReal := prefix_dist_le_codeChain hFin origin h₁
      have hMid := hWithin mid (hPrefix.trans_lt hStart)
      have hNext : D mid + w₂.toReal < cutoff := by linarith only [h, hPrefix]
      exact CodeChain.concat (ih₁ hx hMid (Or.inl hStart)) (ih₂ hMid hy (Or.inl hNext))
    · have hEnd : D y + w₂.toReal < cutoff := by linarith only [h, ENNReal.toReal_nonneg (a := w₁)]
      have hPrefix : D mid ≤ D y + w₂.toReal := prefix_dist_le_codeChain hFin origin (CodeChain.reverse h₂)
      have hMid := hWithin mid (hPrefix.trans_lt hEnd)
      have hNext : D mid + w₁.toReal < cutoff := by linarith only [h, hPrefix]
      exact CodeChain.concat (ih₁ hx hMid (Or.inr hNext)) (ih₂ hMid hy (Or.inr hEnd))
  | reverse _ ih => exact CodeChain.reverse (ih hy hx hNear.symm)

end WP.V5.Brownian.TangentCoding
