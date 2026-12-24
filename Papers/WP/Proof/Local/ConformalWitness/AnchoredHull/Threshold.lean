import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OuterArea

/-! The exact original large-domain threshold deduction from the (X.4)
anchor and the two inequalities in (X.5), on the same actual surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped UpperHalfPlane ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.V5.Local WP.V5.Local.Representation

/-- The exact coefficient printed in the eventual anchored inequality. -/
def anchoredIsoperimetricCoefficient (h : ℝ) : ℝ := h / (2 * (1 + h))

/-- The two explicit thresholds in the paper and a unit strict margin. -/
def anchoredAreaThreshold (h pK M : ℝ) : ℝ :=
  max 1 (max (pK / anchoredIsoperimetricCoefficient h) ((1 + h) * M) + 1)

theorem anchoredAreaThreshold_one_le (h pK M : ℝ) :
    1 ≤ anchoredAreaThreshold h pK M := le_max_left _ _

/-- The anchored contradiction absorbs any outward rounding error.
The approximation needs only arbitrarily small positive additive slack. -/
theorem anchored_perimeter_lower_of_approximating_caps
    (h pK A p M : ℝ) (hh : 0 < h)
    (hApprox : ∀ ε > 0, ∃ B pC : ℝ,
      pC ≤ p + pK + ε ∧ A - (p + pK + ε) ≤ B ∧ (pC ≤ h * B → B ≤ M))
    (hLarge : anchoredAreaThreshold h pK M ≤ A) :
    anchoredIsoperimetricCoefficient h * A ≤ p := by
  let κ := anchoredIsoperimetricCoefficient h
  have hκ : 0 < κ := div_pos hh (by positivity)
  have h₁ : pK / κ < A := by
    apply lt_of_lt_of_le _ hLarge
    unfold anchoredAreaThreshold
    have hm : pK / κ ≤ max (pK / κ) ((1 + h) * M) := le_max_left _ _
    exact (lt_add_of_le_of_pos hm zero_lt_one).trans_le (le_max_right _ _)
  have h₂ : (1 + h) * M < A := by
    apply lt_of_lt_of_le _ hLarge
    unfold anchoredAreaThreshold
    have hm : (1 + h) * M ≤ max (pK / κ) ((1 + h) * M) := le_max_right _ _
    exact (lt_add_of_le_of_pos hm zero_lt_one).trans_le (le_max_right _ _)
  by_contra! hSmall
  have hk : pK < κ * A := by
    simpa only [mul_comm] using (div_lt_iff₀ hκ).mp h₁
  let ε := κ * A - pK
  have hε : 0 < ε := sub_pos.mpr hk
  obtain ⟨B,pC,hPerim,hArea,hBad⟩ := hApprox ε hε
  have hk' : p + pK + ε < (h / (1 + h)) * A := by
    have he : 2 * κ = h / (1 + h) := by
      dsimp only [κ, anchoredIsoperimetricCoefficient]
      field_simp
    rw [← he]
    change p < κ * A at hSmall
    dsimp only [ε]
    linarith
  have hComplement : A - h / (1 + h) * A = A / (1 + h) := by
    have hne : 1 + h ≠ 0 := by positivity
    field_simp
    ring
  have hAC : A / (1 + h) < B := by
    rw [← hComplement]
    exact (sub_lt_sub_left hk' A).trans_le hArea
  have hb : pC ≤ h * B := by
    have hp : pC < (h / (1 + h)) * A := hPerim.trans_lt hk'
    have hh' : h * (A / (1 + h)) < h * B := mul_lt_mul_of_pos_left hAC hh
    exact hp.le.trans (by convert hh'.le using 1; ring)
  have hMismatch : M < A / (1 + h) := (lt_div_iff₀ (by positivity)).mpr
    (by simpa only [mul_comm] using h₂)
  exact hMismatch.not_gt (hAC.trans_le (hBad hb))

/-- If the outer cap produced by (X.5) contains the same core, its area
anchor forces the exact (X.6) perimeter lower bound for that large domain.
The literal old-area and waist inequalities are used at this endpoint. -/
theorem actual_anchored_perimeter_lower_of_outer_cap (Γ : SurfaceGroup)
    (Caps : Set (Set (OrbitSurface Γ))) (Y₀ D C : Set (OrbitSurface Γ))
    (hCore : Y₀ ⊆ C)
    (hAnchor : sSup (area Γ '' {K ∈ Caps | Y₀ ⊆ K}) < ⊤)
    (h pK pD pC : ℝ) (hh : 0 < h)
    (hBad : pC ≤ h * (area Γ C).toReal → C ∈ Caps)
    (hPerim : pC ≤ pD + pK)
    (hArea : (area Γ D).toReal - (pD + pK) ≤ (area Γ C).toReal)
    (hLarge : anchoredAreaThreshold h pK (sSup (area Γ '' {K ∈ Caps | Y₀ ⊆ K})).toReal ≤
      (area Γ D).toReal) :
    anchoredIsoperimetricCoefficient h * (area Γ D).toReal ≤ pD := by
  apply anchored_perimeter_lower_of_approximating_caps h pK (area Γ D).toReal pD
    (sSup (area Γ '' {K ∈ Caps | Y₀ ⊆ K})).toReal hh _ hLarge
  intro ε hε
  refine ⟨(area Γ C).toReal,pC,by linarith only [hPerim,hε], by linarith only [hArea,hε],?_⟩
  intro hBadCap
  have hCap : area Γ C ≤ sSup (area Γ '' {K ∈ Caps | Y₀ ⊆ K}) :=
    le_sSup ⟨C, ⟨hBad hBadCap, hCore⟩, rfl⟩
  exact ENNReal.toReal_mono hAnchor.ne hCap

end WP.V5.Local.ConformalWitness.AnchoredHull
