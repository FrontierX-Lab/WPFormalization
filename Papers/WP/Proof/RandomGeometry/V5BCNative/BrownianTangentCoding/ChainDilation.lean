import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.Chain

/-! An actual bijection of coding times carries each zero move and each
scaled label leg, and therefore carries the original chain infimum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ENNReal

namespace WP.V5.Brownian.TangentCoding

variable {A B : Type*} (R : A → A → Prop) (S : B → B → Prop)
  (cost : A → A → ℝ≥0∞) (cost' : B → B → ℝ≥0∞)

private theorem map_scaled_chain (f : A → B) (a : ℝ≥0∞)
    (hR : ∀ x y, R x y → S (f x) (f y))
    (hCost : ∀ x y, cost' (f x) (f y) = a*cost x y)
    {x y : A} {r : ℝ≥0∞} (h : CodeChain R cost x y r) :
    CodeChain S cost' (f x) (f y) (a*r) := by
  induction h with
  | nil x => simpa only [mul_zero] using CodeChain.nil (R:=S) (cost:=cost') (f x)
  | sameTreePoint h =>
    simpa only [mul_zero] using CodeChain.sameTreePoint (cost:=cost') (hR _ _ h)
  | labelLeg x y =>
    rw [← hCost]
    exact CodeChain.labelLeg (f x) (f y)
  | concat _ _ h₁ h₂ => rw [mul_add]; exact CodeChain.concat h₁ h₂
  | reverse _ h => exact CodeChain.reverse h

private theorem map_chainEDistance_le (f : A → B) (a : ℝ≥0∞) (ha : a ≠ ⊤)
    (hR : ∀ x y, R x y → S (f x) (f y))
    (hCost : ∀ x y, cost' (f x) (f y) = a*cost x y) (x y : A) :
    chainEDistance S cost' (f x) (f y) ≤ a*chainEDistance R cost x y := by
  let C := {r : ℝ≥0∞ // CodeChain R cost x y r}
  let _ : Nonempty C := ⟨⟨cost x y,CodeChain.labelLeg x y⟩⟩
  have hc : chainEDistance R cost x y = ⨅ c : C, c.val := by
    rw [iInf_subtype]
    rfl
  rw [hc,ENNReal.mul_iInf (by exact fun h => (ha h).elim)]
  exact le_iInf fun c =>
    chainEDistance_le S cost' (map_scaled_chain R S cost cost' f a hR hCost c.property)

theorem chainEDistance_dilation (f : A ≃ B) (a : ℝ≥0∞) (ha₀ : a ≠ 0) (haTop : a ≠ ⊤)
    (hR : ∀ x y, S (f x) (f y) ↔ R x y)
    (hCost : ∀ x y, cost' (f x) (f y) = a*cost x y) (x y : A) :
    chainEDistance S cost' (f x) (f y) = a*chainEDistance R cost x y := by
  apply le_antisymm (map_chainEDistance_le R S cost cost' f a haTop (fun x y => (hR x y).mpr) hCost x y)
  have hInvR (u v : B) (h : S u v) : R (f.symm u) (f.symm v) :=
    (hR _ _).mp (by simpa only [Equiv.apply_symm_apply] using h)
  have hInvC (u v : B) : cost (f.symm u) (f.symm v) = a⁻¹*cost' u v := by
    have h := hCost (f.symm u) (f.symm v)
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
    rw [h,← mul_assoc,ENNReal.inv_mul_cancel ha₀ haTop,one_mul]
  have h := map_chainEDistance_le S R cost' cost f.symm a⁻¹ (ENNReal.inv_ne_top.mpr ha₀)
    hInvR hInvC (f x) (f y)
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h
  exact (mul_le_mul' (le_rfl : a ≤ a) h).trans_eq (by rw [← mul_assoc,ENNReal.mul_inv_cancel ha₀ haTop,one_mul])

end WP.V5.Brownian.TangentCoding
