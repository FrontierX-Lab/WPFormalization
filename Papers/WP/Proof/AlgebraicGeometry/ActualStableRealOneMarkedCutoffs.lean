import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedSwitch

/-! A pair of coefficient discs covering the true complex orbits at every scale. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open ComplexEtale StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))

open Pieces Filter
open scoped _root_.Topology ContDiff
variable (f : Frame)

def bump (b : Bool) (r : ℝ) (h : 0 < r) : Cutoff (fullPieces f) :=
  let v : ContDiffBump (0 : Model 1) := ⟨r, 2 * r, h, by linarith⟩
  { target := label b
    support := Metric.closedBall 0 (2 * r)
    compact := isCompact_closedBall _ _
    inside := Set.subset_univ _
    weight := v
    smooth := v.contDiff
    nonneg := fun _ => v.nonneg
    supported := fun _ hx => Metric.mem_closedBall.mpr
      (le_of_not_ge fun he => hx (v.zero_of_le_dist he)) }

theorem bump_one (b : Bool) {r : ℝ} (h : 0 < r) {x : Model 1} (hx : ‖x‖ ≤ r) :
    (bump f b r h).weight x = 1 := by
  let v : ContDiffBump (0 : Model 1) := ⟨r, 2 * r, h, by linarith⟩
  exact v.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))

theorem bump_active (b : Bool) {r : ℝ} (h : 0 < r) {x : Model 1} (hx : ‖x‖ ≤ r) :
    (bump f b r h).active (label b) x := by
  have h₁ := bump_one f b h hx
  exact ⟨⟨⟨x, (bump f b r h).supported x (h₁ ▸ one_ne_zero)⟩, 𝟙 _⟩, h₁.symm ▸ zero_lt_one⟩

variable {r s : ℝ} (hr : 0 < r) (hs : 0 < s)

private theorem mul_lt_mul_of_nonneg_of_pos {a b c d : ℝ} (h₁ : a < b) (h₂ : c < d)
    (hc : 0 < c) (hb : 0 < b) : a * c < b * d :=
  (mul_lt_mul_of_pos_right h₁ hc).trans (mul_lt_mul_of_pos_left h₂ hb)

theorem covers_two (he : r ^ 2 * s ^ 3 = 1)
    (i : Index normalized) (x : Model 1) :
    (bump f true r hr).active i x ∨ (bump f false s hs).active i x := by
  obtain ⟨a⟩ := relabel_point f i x
  suffices (bump f true r hr).active (label i.1) x ∨
      (bump f false s hs).active (label i.1) x from
    this.imp (fun h => Cutoff.active_transfer _ a h)
      (fun h => Cutoff.active_transfer _ a h)
  cases i.1
  · rcases le_or_gt ‖x‖ s with h | h
    · exact Or.inr (bump_active f false hs h)
    obtain ⟨y,⟨a⟩⟩ := cross_right f x (hs.trans h)
    have hy : ‖y‖ ≤ r := by
      by_contra! hy
      have hlt := mul_lt_mul_of_nonneg_of_pos (pow_lt_pow_left₀ hy hr.le (by decide : 2 ≠ 0))
        (pow_lt_pow_left₀ h hs.le (by decide : 3 ≠ 0)) (pow_pos hs _) (pow_pos (hr.trans hy) _)
      rw [he, cross_norm f y x (inv a)] at hlt
      exact lt_irrefl _ hlt
    exact Or.inl (Cutoff.active_transfer _ a (bump_active f true hr hy))
  · rcases le_or_gt ‖x‖ r with h | h
    · exact Or.inl (bump_active f true hr h)
    obtain ⟨y,⟨a⟩⟩ := cross_left f x (hr.trans h)
    have hy : ‖y‖ ≤ s := by
      by_contra! hy
      have hlt := mul_lt_mul_of_nonneg_of_pos (pow_lt_pow_left₀ h hr.le (by decide : 2 ≠ 0))
        (pow_lt_pow_left₀ hy hs.le (by decide : 3 ≠ 0)) (pow_pos hs _) (pow_pos (hr.trans h) _)
      rw [he, cross_norm f x y a] at hlt
      exact lt_irrefl _ hlt
    exact Or.inr (Cutoff.active_transfer _ a (bump_active f false hs hy))

def discs (he : r ^ 2 * s ^ 3 = 1) : FiniteCover (fullPieces f) 2 where
  piece k := if k = 0 then bump f true r hr else bump f false s hs
  covers := by
    intro i z _
    rcases covers_two f hr hs he i z with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
