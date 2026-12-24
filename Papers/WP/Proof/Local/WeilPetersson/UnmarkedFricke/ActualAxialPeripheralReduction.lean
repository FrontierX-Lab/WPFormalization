import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.NormalizedFrickePair
import Papers.WP.Proof.Local.AnnularJointBorel.GroupFamily

/-! An actual positive peripheral turn reduces its oriented axial change
of frame to one compact interval of axial translations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_add diagonal_val)

local notation "D" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "q" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)

private theorem projective_diagonal_of_offDiagonal_zero (A : SL(2, ℝ))
    (h01 : A 0 1 = 0) (h10 : A 1 0 = 0) :
    ∃ t : ℝ, (A : PSL2) = (D t : PSL2) := by
  have hdet : A 0 0 * A 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, h01, h10, mul_zero, sub_zero] using A.property
  have ha : A 0 0 ≠ 0 := by
    intro ha
    rw [ha, zero_mul] at hdet
    exact zero_ne_one hdet
  let t := 2 * Real.log |A 0 0|
  have hE : Real.exp (t / 2) = |A 0 0| := by
    rw [show t / 2 = Real.log |A 0 0| by dsimp [t]; ring, Real.exp_log (abs_pos.mpr ha)]
  have hd : A 1 1 = (A 0 0)⁻¹ := by
    rw [← one_div, eq_div_iff ha, mul_comm]
    exact hdet
  refine ⟨t, ?_⟩
  rcases lt_or_gt_of_ne ha with hn | hp
  · have he : -A = D t := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diagonal_val, h01, h10, hE, abs_of_neg hn, hd, inv_neg]
    exact (projective_class_neg_eq A).symm.trans (congrArg q he)
  · have he : A = D t := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diagonal_val, h01, h10, hE, abs_of_pos hp, hd]
    exact congrArg q he

private def projectedDiagonal : Multiplicative ℝ →* PSL2 where
  toFun t := q (D t.toAdd)
  map_one' := by
    have he : D 0 = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagonal_val]
    change q (D 0) = 1
    rw [he, map_one]
  map_mul' s t := by
    change q (D (s.toAdd + t.toAdd)) = _
    rw [diagonal_add, map_mul]

private theorem diagonal_projective_zpow_mul (L t : ℝ) (m : ℤ) :
    (q (D L)) ^ m * q (D t) = q (D ((m : ℝ) * L + t)) := by
  have h := map_zpow projectedDiagonal (Multiplicative.ofAdd L) m
  change q (D (m • L)) = (q (D L)) ^ m at h
  rw [← h, ← map_mul, ← diagonal_add, zsmul_eq_mul]

/-- The bounded compact axial interval consists of literal projective matrices. -/
def projectiveAxialInterval (L : ℝ) : Set PSL2 :=
  (fun t : ℝ => (D t : PSL2)) '' Icc 0 L

theorem isCompact_projectiveAxialInterval (L : ℝ) : IsCompact (projectiveAxialInterval L) :=
  isCompact_Icc.image (QuotientGroup.continuous_mk.comp
    WP.V5.Local.AnnularBorel.continuous_physical_diagonal)

/-- Every projective transformation centralizing an oriented axial
translation is a real physical translation in the same frame. -/
theorem exists_projective_axial_frame_translation
    (L : ℝ) (hL : 0 < L) (g : PSL2) (hg : (D L : PSL2) = g * (D L : PSL2) * g⁻¹) :
    ∃ t : ℝ, g = (D t : PSL2) := by
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective g
  change q A = g at hA
  have hEq : (D L : PSL2) = (A * D L * A⁻¹ : SL(2, ℝ)) := by
    change q (D L) = g * q (D L) * g⁻¹ at hg
    change q (D L) = q (A * D L * A⁻¹)
    simpa only [map_mul, map_inv, hA] using hg
  obtain ⟨_, h01, h10⟩ := projective_axial_frame_diagonal L L hL hL A hEq
  rw [← hA]
  exact projective_diagonal_of_offDiagonal_zero A h01 h10

/-- Every original oriented PSL frame change around a positive peripheral
axis has a bounded representative after multiplication by an integer turn. -/
theorem projective_axial_frame_reduce_by_period
    (L : ℝ) (hL : 0 < L) (g : PSL2) (hg : (D L : PSL2) = g * (D L : PSL2) * g⁻¹) :
    ∃ m : ℤ, (D L : PSL2) ^ m * g ∈ projectiveAxialInterval L := by
  obtain ⟨t, ht⟩ := exists_projective_axial_frame_translation L hL g hg
  let m : ℤ := -⌊t / L⌋
  have hLower : (⌊t / L⌋ : ℝ) * L ≤ t :=
    (le_div_iff₀ hL).mp (Int.floor_le _)
  have hUpper : t < ((⌊t / L⌋ : ℝ) + 1) * L :=
    (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
  refine ⟨m, (m : ℝ) * L + t, ⟨?_, ?_⟩, ?_⟩
  · simp only [m, Int.cast_neg, neg_mul]
    linarith only [hLower]
  · simp only [m, Int.cast_neg, neg_mul]
    linarith only [hUpper]
  · change q (D ((m : ℝ) * L + t)) = (q (D L)) ^ m * g
    rw [ht]
    exact (diagonal_projective_zpow_mul L t m).symm

end WP.V5.Local.BorderedSource
