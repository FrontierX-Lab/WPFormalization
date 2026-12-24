import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSiteRounded

/-! A remote mark stays away from the rounded deterministic level. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open Filter Boltzmann Boltzmann.Width Boltzmann.Width.Flux

variable {A K k j N g i n B s d t : ℕ} {U z : ℤ}
    {y : Input n}

theorem remote_label_gap (hA : 0 < A) (hN : 0 < N) (hm : n + 1 ∈ window N)
    (hf : remoteFailure A k j B i n y) (hg : gridIndex A j N n y i = g)
    (hW : 1 ≤ gridWidth A j N) :
    let c := originalPlaneLabelledTreeContour (Nat.succ_pos n) y.1.1
    (3 / 2 : ℝ) ^ j * gridWidth A j N <
      |(c.contour.pointedLabel y.2.1 : ℝ) + gridLevel A j N g| + gridWidth A j N := by
  intro c
  let q := stride (rootSteps n y) j
  let u : ℝ := c.contour.pointedLabel y.2.1
  let e : ℝ := gridLevel A j N g
  have hw : gridWidth A j N ≤ q := (remote_stride hA hN hm hf).1
  have hq : 0 < q := zero_lt_one.trans_le (hW.trans hw)
  have hx : (3 / 2 : ℝ) ^ j < |-u / q - ((i : ℝ) + 1)| := by
    have hh := hf.2.2.1
    rw [label_offset] at hh
    exact hh
  have h₁ := mul_lt_mul_of_pos_right hx hq
  have hmul : |-u / q - ((i : ℝ) + 1)| * q = |-u - ((i : ℝ) + 1) * q| := by
    calc
      _ = |(-u / q - ((i : ℝ) + 1)) * q| := by rw [abs_mul, abs_of_pos hq]
      _ = _ := by rw [sub_mul, div_mul_cancel₀ _ hq.ne']
  rw [hmul] at h₁
  have h₂ : |((i : ℝ) + 1) * q - e| ≤ gridWidth A j N := remote_site hA hN hm hf hg hW
  have h₃ : |-u - ((i : ℝ) + 1) * q| ≤ |u + e| + gridWidth A j N := by
    rw [abs_le]
    obtain ⟨h₄, h₅⟩ := abs_le.mp h₂
    have h₆ := le_abs_self (u + e)
    have h₇ := neg_le_abs (u + e)
    constructor <;> linarith only [h₄, h₅, h₆, h₇]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw (by positivity)) (h₁.trans_le h₃)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
