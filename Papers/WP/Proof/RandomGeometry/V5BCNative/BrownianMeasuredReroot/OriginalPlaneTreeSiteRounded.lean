import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSiteSlope

/-! A single deterministic integer interval covers the three rounded depths. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open Filter Boltzmann Boltzmann.Width Boltzmann.Width.Flux

variable {A K k j N g i n B s d t : ℕ} {U z : ℤ}
    {y : Input n}

def siteRadius (A j N : ℕ) : ℕ := ⌈100 * (A : ℝ) * N / 2 ^ j⌉₊

theorem width_le_step (hA : 0 < A) (j N : ℕ) :
    gridWidth A j N ≤ (A : ℝ) * N / 2 ^ j := by
  have h₁ : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have h₂ : (1 : ℝ) ≤ (A : ℝ) * A := one_le_mul_of_one_le_of_one_le h₁ h₁
  unfold gridWidth
  field_simp
  nlinarith only [h₂, mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg N),
    Nat.cast_nonneg (α := ℝ) N]

theorem site_radius_bounds (hA : 0 < A) (hW : 1 ≤ gridWidth A j N) :
    100 * (A : ℝ) * N / 2 ^ j ≤ siteRadius A j N ∧
      (siteRadius A j N : ℝ) ≤ 101 * (A : ℝ) * N / 2 ^ j ∧
      gridWidth A j N ≤ siteRadius A j N := by
  have ht := width_le_step hA j N
  have h₁ : 100 * (A : ℝ) * N / 2 ^ j ≤ siteRadius A j N := Nat.le_ceil _
  have h₂ : (siteRadius A j N : ℝ) < 100 * (A : ℝ) * N / 2 ^ j + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  refine ⟨h₁, ?_, ?_⟩ <;>
    simp only [div_eq_mul_inv] at ht h₁ h₂ ⊢ <;> linarith only [ht, hW, h₁, h₂]

theorem site_rounded (hA : 0 < A) (hN : 0 < N) (hm : n + 1 ∈ window N)
    (hf : remoteFailure A k j B i n y) (hg : gridIndex A j N n y i = g)
    (hW : 1 ≤ gridWidth A j N) :
    ∀ l ∈ Finset.Icc i (i + 2),
      |-gridLevel A j N g + (atDepth (rootSteps n y) j l : ℤ)| < siteRadius A j N := by
  intro l hl
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hl
  let q := stride (rootSteps n y) j
  have hq : 0 ≤ q := stride_nonneg _ _
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h₁) hq
  have h₄ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h₂) hq
  push_cast at h₄
  have h₅ := abs_le.mp (remote_site hA hN hm hf hg hW)
  have h₆ := (remote_stride hA hN hm hf).2
  have h₇ := (site_radius_bounds hA hW).1
  have h₈ := width_le_step hA j N
  have h₉ := atDepth_bounds (rootSteps n y) j l
  have he : |-(gridLevel A j N g : ℝ) + atDepth (rootSteps n y) j l| < siteRadius A j N := by
    unfold q at h₃ h₄
    simp only [div_eq_mul_inv] at h₆ h₇ h₈
    rw [abs_lt]
    constructor <;> linarith only [h₃, h₄, h₅.1, h₅.2, h₆, h₇, h₈, h₉.1, h₉.2, hW]
  exact_mod_cast he

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
