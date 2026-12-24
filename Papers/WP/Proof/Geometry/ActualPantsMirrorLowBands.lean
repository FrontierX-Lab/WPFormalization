module

public import Papers.WP.Proof.Geometry.ActualPantsReflectionLengths

/-! The three disjoint horizontal bands of the prescribed pants mirror
configuration, including widths at positive height in the tangent cases. -/

@[expose] public section

open Set

namespace WP.V5.Local.BorderedSource

private noncomputable def widthAtHeight (R y : ℝ) : ℝ := Real.sqrt (R ^ 2 - y ^ 2)

private theorem widthAtHeight_pos {R y : ℝ} (hy : 0 < y) (h : y < R) :
    0 < widthAtHeight R y := by
  apply Real.sqrt_pos.2
  nlinarith [mul_pos (sub_pos.mpr h) (add_pos (hy.trans h) hy)]

private theorem widthAtHeight_sq {R y : ℝ} (hy : 0 < y) (h : y < R) :
    widthAtHeight R y ^ 2 = R ^ 2 - y ^ 2 := by
  apply Real.sq_sqrt
  nlinarith [mul_pos (sub_pos.mpr h) (add_pos (hy.trans h) hy)]

private theorem widthAtHeight_lt {R y : ℝ} (hy : 0 < y) (h : y < R) :
    widthAtHeight R y < R := by
  apply (sq_lt_sq₀ (widthAtHeight_pos hy h).le (hy.trans h).le).mp
  rw [widthAtHeight_sq hy h]
  nlinarith [sq_pos_of_ne_zero hy.ne']

private theorem widthAtHeight_strictMono {R S y : ℝ} (hy : 0 < y) (hR : y < R) (hRS : R < S) :
    widthAtHeight R y < widthAtHeight S y := by
  have hS := hR.trans hRS
  apply (sq_lt_sq₀ (widthAtHeight_pos hy hR).le (widthAtHeight_pos hy hS).le).mp
  rw [widthAtHeight_sq hy hR, widthAtHeight_sq hy hS]
  nlinarith [mul_pos (sub_pos.mpr hRS) (add_pos (hy.trans hR) (hy.trans hS))]

private theorem widthAtHeight_loss_lt {R S y : ℝ} (hy : 0 < y) (hR : y < R) (hRS : R < S) :
    S - widthAtHeight S y < R - widthAtHeight R y := by
  let u := widthAtHeight R y
  let v := widthAtHeight S y
  have hS := hR.trans hRS
  have hu : 0 < u := widthAtHeight_pos hy hR
  have hv : 0 < v := widthAtHeight_pos hy hS
  have huGap : 0 < R - u := sub_pos.mpr (widthAtHeight_lt hy hR)
  have hvGap : 0 < S - v := sub_pos.mpr (widthAtHeight_lt hy hS)
  have hRProd : (R - u) * (R + u) = y ^ 2 := by
    nlinarith only [widthAtHeight_sq hy hR]
  have hSProd : (S - v) * (S + v) = y ^ 2 := by
    nlinarith only [widthAtHeight_sq hy hS]
  have hSum : R + u < S + v := add_lt_add hRS (widthAtHeight_strictMono hy hR hRS)
  by_contra hn
  have h1 := mul_lt_mul_of_pos_left hSum hvGap
  have h2 := mul_le_mul_of_nonneg_right (le_of_not_gt hn) (add_pos (hy.trans hR) hu).le
  linarith only [h1, h2, hRProd, hSProd]

/-- At every sufficiently low positive height the original chamber is the
union of three strictly separated closed horizontal intervals. Each interval
has positive width, even when its limiting ideal interval is a point. -/
theorem pants_mirror_three_horizontal_bands (R₀ R₁ r x y : ℝ)
    (hy : 0 < y) (hy₀ : y < R₀) (hyr : y < r) (hRing : R₀ < R₁)
    (hInner : R₀ + r ≤ x) (hOuter : x + r ≤ R₁) :
    ∃ u₀ u₁ u : ℝ,
      u₀ = Real.sqrt (R₀ ^ 2 - y ^ 2) ∧ u₁ = Real.sqrt (R₁ ^ 2 - y ^ 2) ∧
      u = Real.sqrt (r ^ 2 - y ^ 2) ∧
      -u₁ < -u₀ ∧ -u₀ < u₀ ∧ u₀ < x - u ∧ x - u < x + u ∧ x + u < u₁ ∧
      {a : ℝ | R₀ ^ 2 ≤ a ^ 2 + y ^ 2 ∧ a ^ 2 + y ^ 2 ≤ R₁ ^ 2 ∧
        r ^ 2 ≤ (a - x) ^ 2 + y ^ 2} =
        Icc (-u₁) (-u₀) ∪ Icc u₀ (x - u) ∪ Icc (x + u) u₁ := by
  let u₀ := widthAtHeight R₀ y
  let u₁ := widthAtHeight R₁ y
  let u := widthAtHeight r y
  have hy₁ : y < R₁ := hy₀.trans hRing
  have hu₀ : 0 < u₀ := widthAtHeight_pos hy hy₀
  have hu₁ : 0 < u₁ := widthAtHeight_pos hy hy₁
  have hu : 0 < u := widthAtHeight_pos hy hyr
  have hOrder : u₀ < u₁ := widthAtHeight_strictMono hy hy₀ hRing
  have hInnerStrict : u₀ < x - u := by
    linarith [widthAtHeight_lt hy hy₀, widthAtHeight_lt hy hyr]
  have hOuterStrict : x + u < u₁ := by
    have hrR : r < R₁ := by linarith
    linarith [widthAtHeight_loss_lt hy hyr hrR]
  refine ⟨u₀, u₁, u, rfl, rfl, rfl, by linarith, by linarith, hInnerStrict, by linarith,
    hOuterStrict, ?_⟩
  have hInside {R a : ℝ} (hR : y < R) :
      a ^ 2 + y ^ 2 ≤ R ^ 2 ↔ -widthAtHeight R y ≤ a ∧ a ≤ widthAtHeight R y := by
    rw [← abs_le]
    have hs := sq_le_sq₀ (abs_nonneg a) ((widthAtHeight_pos hy hR).le)
    rw [sq_abs, widthAtHeight_sq hy hR] at hs
    rw [← hs]
    constructor <;> intro h <;> linarith
  have hOutside {R a : ℝ} (hR : y < R) :
      R ^ 2 ≤ a ^ 2 + y ^ 2 ↔ a ≤ -widthAtHeight R y ∨ widthAtHeight R y ≤ a := by
    have hs := sq_le_sq₀ (widthAtHeight_pos hy hR).le (abs_nonneg a)
    rw [sq_abs, widthAtHeight_sq hy hR, le_abs] at hs
    constructor
    · intro h
      rcases hs.mp (by linarith) with h₀ | h₁
      · exact Or.inr h₀
      · exact Or.inl (by linarith)
    · intro h
      rcases h with h | h
      · have h' := hs.mpr (Or.inr (by linarith))
        linarith
      · have h' := hs.mpr (Or.inl h)
        linarith
  ext a
  change (_ ∧ _ ∧ _) ↔
    ((-u₁ ≤ a ∧ a ≤ -u₀) ∨ (u₀ ≤ a ∧ a ≤ x - u)) ∨ (x + u ≤ a ∧ a ≤ u₁)
  rw [hOutside hy₀, hInside hy₁, hOutside hyr]
  constructor
  · rintro ⟨ha | ha, ⟨ha₁, ha₂⟩, hax | hax⟩
    · exact Or.inl (Or.inl ⟨ha₁, ha⟩)
    · exact Or.inl (Or.inl ⟨ha₁, ha⟩)
    · exact Or.inl (Or.inr ⟨ha, by linarith⟩)
    · exact Or.inr ⟨by linarith, ha₂⟩
  · rintro ((⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) | ⟨h₁, h₂⟩)
    · exact ⟨Or.inl h₂, ⟨h₁, by linarith⟩, Or.inl (by linarith)⟩
    · exact ⟨Or.inr h₁, ⟨by linarith, by linarith⟩, Or.inl (by linarith)⟩
    · exact ⟨Or.inr (by linarith), ⟨by linarith, h₂⟩, Or.inr (by linarith)⟩

end WP.V5.Local.BorderedSource
