import Papers.WP.Proof.Geometry.ActualPantsReflectionChamber
import Papers.WP.Proof.Geometry.ActualPantsMirrorLowBands

/-! The three low horizontal bands upstairs are the bands of the actual
closed reflection chamber. -/

noncomputable section

open scoped UpperHalfPlane MatrixGroups Matrix
open Set

namespace WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.ConvexDomain

private theorem semicircleFrame_zero_iff (a R : ℝ) (hR : 0 < R) (z : ℍ) :
    ((semicircleFrame a R hR)⁻¹ • z).re = 0 ↔
      (z.re - a) ^ 2 + z.im ^ 2 = R ^ 2 := by
  unfold semicircleFrame
  rw [endpointFrame_inv_re_eq_zero_iff]
  constructor <;> intro h <;> nlinarith only [h]

private theorem quarterTurn_inv_zero_iff (z : ℍ) :
    (Classification.quarterTurn⁻¹ • z).re = 0 ↔ z.re = 0 := by
  have ha : Classification.quarterTurn⁻¹ 0 0 = 0 := by
    rw [Classification.quarterTurn_inv_val]
    rfl
  have hd : Classification.quarterTurn⁻¹ 1 1 = 0 := by
    rw [Classification.quarterTurn_inv_val]
    rfl
  obtain ⟨he, hp⟩ := antidiagonal_re Classification.quarterTurn⁻¹ ha hd z
  rw [he, div_eq_zero_iff, or_iff_left hp.ne', neg_eq_zero]

private theorem nonneg_iff_of_nonpos_and_zero_iff (a b : ℝ)
    (hLe : a ≤ 0 ↔ b ≤ 0) (hZero : a = 0 ↔ b = 0) : 0 ≤ a ↔ 0 ≤ b := by
  have he : a ≠ 0 ↔ b ≠ 0 := not_congr hZero
  rw [← not_lt, ← not_lt, lt_iff_le_and_ne, lt_iff_le_and_ne, hLe, he]

/-- The actual chamber is inside the outer semicircle and outside both
the inner semicircle and the third semicircle. -/
theorem mem_prescribedPantsReflectionChamber_iff (R₀ R₁ r x : ℝ)
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hr : 0 < r) (z : ℍ) :
    z ∈ finiteReflectionChamber (prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr) ↔
      R₀ ^ 2 ≤ z.re ^ 2 + z.im ^ 2 ∧ z.re ^ 2 + z.im ^ 2 ≤ R₁ ^ 2 ∧
        r ^ 2 ≤ (z.re - x) ^ 2 + z.im ^ 2 := by
  have hInner (a R : ℝ) (hR : 0 < R) :
      0 ≤ (((semicircleFrame a R hR) * Classification.quarterTurn)⁻¹ • z).re ↔
        R ^ 2 ≤ (z.re - a) ^ 2 + z.im ^ 2 := by
    have hL : (((semicircleFrame a R hR) * Classification.quarterTurn)⁻¹ • z).re ≤ 0 ↔
        (z.re - a) ^ 2 + z.im ^ 2 - R ^ 2 ≤ 0 :=
      (semicircleFrame_reversed_closed_negative a R hR z).trans sub_nonpos.symm
    have hZ : (((semicircleFrame a R hR) * Classification.quarterTurn)⁻¹ • z).re = 0 ↔
        (z.re - a) ^ 2 + z.im ^ 2 - R ^ 2 = 0 := by
      rw [mul_inv_rev, mul_smul, quarterTurn_inv_zero_iff, semicircleFrame_zero_iff,
        sub_eq_zero]
    exact (nonneg_iff_of_nonpos_and_zero_iff _ _ hL hZ).trans sub_nonneg
  have hOuter : 0 ≤ ((semicircleFrame 0 R₁ hR₁)⁻¹ • z).re ↔
      z.re ^ 2 + z.im ^ 2 ≤ R₁ ^ 2 := by
    have hL := semicircleFrame_closed_negative 0 R₁ hR₁ z
    have hZ := semicircleFrame_zero_iff 0 R₁ hR₁ z
    simp only [sub_zero] at hL hZ
    have hL' : ((semicircleFrame 0 R₁ hR₁)⁻¹ • z).re ≤ 0 ↔
        R₁ ^ 2 - (z.re ^ 2 + z.im ^ 2) ≤ 0 := hL.trans sub_nonpos.symm
    have hZ' : ((semicircleFrame 0 R₁ hR₁)⁻¹ • z).re = 0 ↔
        R₁ ^ 2 - (z.re ^ 2 + z.im ^ 2) = 0 := by rw [sub_eq_zero, hZ, eq_comm]
    exact (nonneg_iff_of_nonpos_and_zero_iff _ _ hL' hZ').trans sub_nonneg
  let P := prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr
  have h₀ : 0 ≤ ((P 0)⁻¹ • z).re ↔ R₀ ^ 2 ≤ z.re ^ 2 + z.im ^ 2 := by
    rw [show P 0 = semicircleFrame 0 R₀ hR₀ * Classification.quarterTurn from rfl]
    simpa only [sub_zero] using hInner 0 R₀ hR₀
  have h₁ : 0 ≤ ((P 1)⁻¹ • z).re ↔ z.re ^ 2 + z.im ^ 2 ≤ R₁ ^ 2 := hOuter
  have h₂ : 0 ≤ ((P 2)⁻¹ • z).re ↔ r ^ 2 ≤ (z.re - x) ^ 2 + z.im ^ 2 := hInner x r hr
  constructor
  · intro h
    exact ⟨h₀.mp (h 0), h₁.mp (h 1), h₂.mp (h 2)⟩
  · rintro ⟨ha, hb, hc⟩ i
    fin_cases i
    · exact h₀.mpr ha
    · exact h₁.mpr hb
    · exact h₂.mpr hc

/-- The first actual mirror is precisely the complete inner semicircle. -/
theorem prescribedPantsMirrorFrames_inner_axis (R₀ R₁ r x : ℝ)
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hr : 0 < r) (z : ℍ) :
    z ∈ range (conjugateAxis (prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr 0)) ↔
      z.re ^ 2 + z.im ^ 2 = R₀ ^ 2 := by
  rw [frame_axis_iff]
  change (((semicircleFrame 0 R₀ hR₀) * Classification.quarterTurn)⁻¹ • z).re = 0 ↔ _
  rw [mul_inv_rev, mul_smul, quarterTurn_inv_zero_iff, semicircleFrame_zero_iff, sub_zero]

/-- The second actual mirror is precisely the complete outer semicircle. -/
theorem prescribedPantsMirrorFrames_outer_axis (R₀ R₁ r x : ℝ)
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hr : 0 < r) (z : ℍ) :
    z ∈ range (conjugateAxis (prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr 1)) ↔
      z.re ^ 2 + z.im ^ 2 = R₁ ^ 2 := by
  rw [frame_axis_iff]
  change ((semicircleFrame 0 R₁ hR₁)⁻¹ • z).re = 0 ↔ _
  rw [semicircleFrame_zero_iff, sub_zero]

/-- The third actual mirror is precisely the complete offset semicircle. -/
theorem prescribedPantsMirrorFrames_offset_axis (R₀ R₁ r x : ℝ)
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hr : 0 < r) (z : ℍ) :
    z ∈ range (conjugateAxis (prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr 2)) ↔
      (z.re - x) ^ 2 + z.im ^ 2 = r ^ 2 := by
  rw [frame_axis_iff]
  change (((semicircleFrame x r hr) * Classification.quarterTurn)⁻¹ • z).re = 0 ↔ _
  rw [mul_inv_rev, mul_smul, quarterTurn_inv_zero_iff, semicircleFrame_zero_iff]

/-- On the actual chamber, each of the three low bands remains separated at
positive height, including the two possible cusp tangencies. -/
theorem prescribedPantsReflectionChamber_three_horizontal_bands (R₀ R₁ r x : ℝ)
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hr : 0 < r)
    (hRing : R₀ < R₁) (hInner : R₀ + r ≤ x) (hOuter : x + r ≤ R₁)
    (y : ℝ) (hy : 0 < y) (hy₀ : y < R₀) (hyr : y < r) :
    let u₀ := Real.sqrt (R₀ ^ 2 - y ^ 2)
    let u₁ := Real.sqrt (R₁ ^ 2 - y ^ 2)
    let u := Real.sqrt (r ^ 2 - y ^ 2)
    (-u₁) < -u₀ ∧ -u₀ < u₀ ∧ u₀ < x - u ∧ x - u < x + u ∧ x + u < u₁ ∧
    {a : ℝ | (⟨⟨a, y⟩, hy⟩ : ℍ) ∈
      finiteReflectionChamber (prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr)} =
      Icc (-u₁) (-u₀) ∪ Icc u₀ (x - u) ∪ Icc (x + u) u₁ := by
  obtain ⟨_, _, _, rfl, rfl, rfl, h₀, h₁, h₂, h₃, h₄, he⟩ :=
    pants_mirror_three_horizontal_bands R₀ R₁ r x y hy hy₀ hyr hRing hInner hOuter
  refine ⟨h₀, h₁, h₂, h₃, h₄, ?_⟩
  ext a
  rw [mem_ofPred_eq, mem_prescribedPantsReflectionChamber_iff]
  exact Set.ext_iff.mp he a

end WP.V5.Local.BorderedSource
