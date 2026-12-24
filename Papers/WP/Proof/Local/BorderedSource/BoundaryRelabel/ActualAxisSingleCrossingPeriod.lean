import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualAxisCrossingStableLetter
import Mathlib.Algebra.Order.ToIntervalMod

/-! One actual projected crossing gives only one occurrence of the
corresponding physical wall in any open window of one primitive period. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN

/-- Two points of the actual simple projected axis with time difference
strictly less than a period can coincide only at equal times. -/
theorem actual_simple_axis_equal_projection_within_period
    {Γ : SurfaceGroup} (b : PSLAxis Γ)
    (hSimple : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period))
    {s t : ℝ} (hTime : |s - t| < b.period)
    (hEqual : projection Γ (b.axis s) = projection Γ (b.axis t)) : s = t := by
  let F := projection Γ ∘ b.axis
  let p := b.period
  have hPer : Periodic F p := by
    intro u
    change projection Γ (b.axis (u + b.period)) = projection Γ (b.axis u)
    rw [← b.translates u]
    exact projection_smul Γ b.deck _
  let norm := toIcoMod b.period_pos 0
  have hMem (u : ℝ) : norm u ∈ Ico 0 p := by
    simpa only [zero_add] using toIcoMod_mem_Ico b.period_pos 0 u
  have hVal (u : ℝ) : F (norm u) = F u := by
    obtain ⟨_, n, hn⟩ := (toIcoMod_eq_iff b.period_pos).mp
      (show toIcoMod b.period_pos (0 : ℝ) u = norm u from rfl)
    nth_rw 2 [hn]
    exact (hPer.zsmul n _).symm
  have hm : norm t = norm s := hSimple (hMem t) (hMem s) (by
    change F (norm t) = F (norm s)
    rw [hVal, hVal]
    exact hEqual.symm)
  obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod b.period_pos).mp hm
  change s - t = n • p at hn
  have hn0 : n = 0 := by
    rw [hn, zsmul_eq_mul, abs_mul, abs_of_pos b.period_pos] at hTime
    have ha : |(n : ℝ)| < 1 := by
      by_contra h
      have he := mul_le_mul_of_nonneg_right (le_of_not_gt h) b.period_pos.le
      linarith only [he, hTime]
    have hAbs : |n| < 1 := by exact_mod_cast ha
    rw [abs_lt] at hAbs
    omega
  rw [hn0, zero_zsmul, sub_eq_zero] at hn
  exact hn

/-- Hitting a translate of the original wall is the same as meeting its
original projected geodesic trace at that point. -/
theorem actual_translated_wall_iff_projected_trace
    {Γ : SurfaceGroup} (a : PSLAxis Γ) (x : ℍ) :
    x ∈ FN.translatedWalls a ↔ projection Γ x ∈ projection Γ '' range a.axis := by
  constructor
  · intro hx
    obtain ⟨d, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact ⟨y, hy, (projection_smul Γ d y).symm⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨d, hd⟩ := (projection_eq_iff Γ y x).mp h
    exact mem_iUnion.mpr ⟨d, y, hy, hd⟩

/-- A sole intersection in the actual projected traces forbids a second
physical wall hit in an open primitive window around that intersection. -/
theorem actual_unique_axis_crossing_avoids_other_walls
    {Γ : SurfaceGroup} (a b : PSLAxis Γ)
    (hb : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period))
    (hOne : ((projection Γ '' range a.axis) ∩ (projection Γ '' range b.axis)).Subsingleton)
    (t : ℝ) (ht : b.axis t ∈ FN.translatedWalls a)
    (s : ℝ) (hs : |s - t| < b.period) (hne : s ≠ t) :
    b.axis s ∈ FN.cutComplement a := by
  intro hCross
  have hf₁ : projection Γ (b.axis s) ∈
      (projection Γ '' range a.axis) ∩ (projection Γ '' range b.axis) :=
    ⟨(actual_translated_wall_iff_projected_trace a _).mp hCross, ⟨_, mem_range_self _, rfl⟩⟩
  have hf₂ : projection Γ (b.axis t) ∈
      (projection Γ '' range a.axis) ∩ (projection Γ '' range b.axis) :=
    ⟨(actual_translated_wall_iff_projected_trace a _).mp ht, ⟨_, mem_range_self _, rfl⟩⟩
  exact hne (actual_simple_axis_equal_projection_within_period b hb hs (hOne hf₁ hf₂))

end WP.V5.Local.BorderedSource
