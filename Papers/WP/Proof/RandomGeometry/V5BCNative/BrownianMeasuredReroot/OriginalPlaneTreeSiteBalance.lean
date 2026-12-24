import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSiteMark

/-! Each admissible scale places the marked vertex outside the ancestor band. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open Filter Boltzmann Boltzmann.Width Boltzmann.Width.Flux

variable {A K k j N g i n B s d t : ℕ} {U z : ℤ}
    {y : Input n}

theorem site_balance {a : ℤ} {D W : ℝ} (hU : 5000000 ≤ U) (hs : s ≤ t)
    (hw : W ≤ s) (hd : 4 * (U : ℝ) * t ≤ D)
    (h : D < |(a : ℝ) - z| + W) :
    a < z - 8 * (64 * (t : ℤ)) ∨ z + s + U * t < a := by
  by_contra! hn
  have he : (s : ℤ) ≤ t := by exact_mod_cast hs
  have h₁ : (512 : ℤ) * t ≤ U * t :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have h₂ : |a - z| ≤ s + U * t := by rw [abs_le]; omega
  have h₃ : |(a : ℝ) - z| ≤ s + (U : ℝ) * t := by exact_mod_cast h₂
  have h₄ : (s : ℝ) ≤ t := by exact_mod_cast hs
  have h₅ : (512 : ℝ) * t ≤ (U : ℝ) * t := by exact_mod_cast h₁
  linarith only [hw, hd, h, h₃, h₄, h₅, Nat.cast_nonneg (α := ℝ) t]

theorem site_distant (hA : 0 < A) (hN : 0 < N) (hm : n + 1 ∈ window N)
    (hf : remoteFailure A k j B i n y) (hg : gridIndex A j N n y i = g)
    (hW : 1 ≤ gridWidth A j N) (hU : 5000000 ≤ U)
    (hs : siteRadius A j N ≤ t)
    (hd : 4 * (U : ℝ) * t ≤ (3 / 2 : ℝ) ^ j * gridWidth A j N) :
    let c := originalPlaneLabelledTreeContour (Nat.succ_pos n) y.1.1
    let z := -gridLevel A j N g
    c.contour.pointedLabel y.2.1 < z - 8 * (↑(64 * t : ℕ) : ℤ) ∨
      z + siteRadius A j N + U * t < c.contour.pointedLabel y.2.1 := by
  intro c z
  rw [Nat.cast_mul, Nat.cast_ofNat]
  apply site_balance hU hs (site_radius_bounds hA hW).2.2 hd
  unfold z
  rw [Int.cast_neg, sub_neg_eq_add]
  exact remote_label_gap hA hN hm hf hg hW

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
