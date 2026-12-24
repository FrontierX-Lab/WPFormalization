import Papers.WP.Proof.Local.ConformalWitness.OpenRootScreens.RadialLevel

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.OpenRootScreens

open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel.Axial

/-- Every integer power translates the SAME actual radial phase. -/
theorem radialLevel_diagonal_zpow (L : ℝ) (n : ℤ) (z : ℍ) :
    radialLevel (diagonal L ^ n • z) = radialLevel z + n * L := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_one_add, mul_smul, radialLevel_diagonal, ih]
    simp only [Int.cast_add, Int.cast_one]
    ring
  | pred n ih =>
    have he := radialLevel_diagonal L (diagonal L ^ (-(n : ℤ) - 1) • z)
    rw [← mul_smul, ← zpow_one_add, show 1 + (-(n : ℤ) - 1) = -(n : ℤ) by omega, ih] at he
    simp only [Int.cast_neg, Int.cast_natCast] at he
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
    linarith

/-- The ORIGINAL affine Klein parameter is strictly increasing in radial
phase along a positive cyclic chord, at EVERY base point, including off-axis. -/
theorem diagonal_chord_radialLevel_strictMono (L : ℝ) (hL : 0 < L) (z : ℍ) :
    StrictMono (fun t : unitInterval => radialLevel (kleinSegment z (diagonal L • z) t)) := by
  have hk : (klein z).im < (klein (diagonal L • z)).im :=
    (klein_im_lt_iff_radialLevel_lt _ _).mpr (by rw [radialLevel_diagonal]; linarith)
  intro s t hst
  apply (klein_im_lt_iff_radialLevel_lt _ _).mp
  simp only [klein_kleinSegment, Complex.add_im, Complex.real_smul, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hst' : (s : ℝ) < (t : ℝ) := hst
  have hm := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hst')
  nlinarith

/-- Integer radial phase differences in a CLOSED primitive period have
only equality or the two actual endpoint pairs. -/
theorem integer_shift_closed_fibers (L : ℝ) (hL : 0 < L) (x y : ℝ)
    (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) (n : ℤ) (he : y - x = n * L) :
    x = y ∨ (x = 0 ∧ y = L) ∨ (x = L ∧ y = 0) := by
  have hnlow : (-1 : ℝ) ≤ n := (mul_le_mul_iff_left₀ hL).mp (by nlinarith [hx.2, hy.1])
  have hnhigh : (n : ℝ) ≤ 1 := (mul_le_mul_iff_left₀ hL).mp (by nlinarith [hx.1, hy.2])
  have hnlow' : (-1 : ℤ) ≤ n := by exact_mod_cast hnlow
  have hnhigh' : n ≤ (1 : ℤ) := by exact_mod_cast hnhigh
  have hncase : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  rcases hncase with hncase | hncase | hncase
  · right; right
    have he' : y - x = -L := by simpa only [hncase, Int.cast_neg, Int.cast_one, neg_one_mul] using he
    constructor <;> linarith [hx.2, hy.1]
  · left
    have he' : y - x = 0 := by simpa only [hncase, Int.cast_zero, zero_mul] using he
    linarith
  · right; left
    have he' : y - x = L := by simpa only [hncase, Int.cast_one, one_mul] using he
    constructor <;> linarith [hx.1, hy.2]

/-- No actual signed power creates an unintended self contact of a cyclic
geodesic chord at ANY base point. The on-axis adjacent-interval case is
included, rather than assumed to be a transverse intersection. -/
theorem diagonal_chord_power_fibers (L : ℝ) (hL : 0 < L) (z : ℍ)
    (s t : unitInterval) (n : ℤ)
    (he : diagonal L ^ n • kleinSegment z (diagonal L • z) s =
      kleinSegment z (diagonal L • z) t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  let F : unitInterval → ℝ := fun r => radialLevel (kleinSegment z (diagonal L • z) r)
  have hF : StrictMono F := diagonal_chord_radialLevel_strictMono L hL z
  have hF0 : F 0 = radialLevel z := by
    change radialLevel (kleinSegment z (diagonal L • z) 0) = _
    exact congrArg radialLevel (kleinSegment_zero z (diagonal L • z))
  have hF1 : F 1 = radialLevel z + L := by
    change radialLevel (kleinSegment z (diagonal L • z) 1) = _
    exact (congrArg radialLevel (kleinSegment_one z (diagonal L • z))).trans (radialLevel_diagonal L z)
  have hbound (r : unitInterval) : F r - F 0 ∈ Icc 0 L := by
    have h0 := hF.monotone (show (0 : unitInterval) ≤ r from bot_le)
    have h1 := hF.monotone (show r ≤ (1 : unitInterval) from le_top)
    constructor <;> linarith [hF0, hF1]
  have hphase : (F t - F 0) - (F s - F 0) = (n : ℝ) * L := by
    have hh := congrArg radialLevel he
    rw [radialLevel_diagonal_zpow] at hh
    change F s + (n : ℝ) * L = F t at hh
    linarith
  have hend0 (r : unitInterval) (hr : F r - F 0 = 0) : r = 0 :=
    hF.injective (by linarith)
  have hend1 (r : unitInterval) (hr : F r - F 0 = L) : r = 1 :=
    hF.injective (by linarith [hF0, hF1])
  rcases integer_shift_closed_fibers L hL _ _ (hbound s) (hbound t) n hphase with h | h | h
  · exact Or.inl (hF.injective (by linarith))
  · exact Or.inr (Or.inl ⟨hend0 s h.1, hend1 t h.2⟩)
  · exact Or.inr (Or.inr ⟨hend1 s h.1, hend0 t h.2⟩)

end WP.V5.Local.ConformalWitness.OpenRootScreens
