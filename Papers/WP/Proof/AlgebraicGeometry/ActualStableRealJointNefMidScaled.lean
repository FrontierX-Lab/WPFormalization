import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidSums
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefMidJets

/-! Cancel the common power before checking inequalities at each diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid

open WP.External WP.Analysis.DifferentialPolynomials

local notation "ρ" => (Real.pi ^ 2 / 2)

def MassTest (g N : ℕ) : Prop :=
  bm g N / 2 + 32 / 9 * wm g N ≤ 1 / 10 * lo g (3 * g - 1 - N) ∧
    bm g N ≤ 6 / 25 * lo g (3 * g - 1 - N)

theorem scaled {g N m : ℕ} (he : N + m = 3 * g - 1) (hc : MassTest g N) :
    (bm g N : ℝ) * ρ ^ m / 2 + 32 / 9 * ((wm g N : ℝ) * ρ ^ m) ≤
      1 / 10 * (crossU g * crossShape Bessel.T g m) ∧
    (bm g N : ℝ) * ρ ^ m ≤ 6 / 25 * (crossU g * crossShape Bessel.T g m) := by
  unfold MassTest at hc
  rw [show 3 * g - 1 - N = m by omega] at hc
  have h₁ := (Rat.cast_le (K := ℝ)).mpr hc.1
  have h₂ := (Rat.cast_le (K := ℝ)).mpr hc.2
  push_cast at h₁ h₂
  have hp : (0 : ℝ) ≤ ρ ^ m := by positivity
  rw [lo_real]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right h₁ hp,
    mul_le_mul_of_nonneg_right h₂ hp]

theorem middle_bounds (P : PsiTheory) {g m k l : ℕ}
    (hg : 2 ≤ g) (hk : 2 ≤ k) (hl : 2 ≤ l) (he : k + l + m = 3 * g - 1)
    (hd : MassTest g (k + l))
    (h : ∀ j, 1 ≤ j → j < g → CrossLower P Bessel.T j)
    (ha : crossU g * crossShape Bessel.T g m ≤ Progression.W P g (k + l - 1)) :
    -(1 / 10) * Progression.W P g (k + l - 1) ≤ Progression.G P g k l ∧
      Progression.G P g k l ≤ 6 / 25 * Progression.W P g (k + l - 1) := by
  have hb : CrossB Bessel.T (projectedB P) g := fun j hj ht => (h j hj ht).b
  have hu : CrossW Bessel.T (Progression.W P) g :=
    fun j hj ht => (h j (by omega) ht).w hj
  have hc : CrossC P g := fun j _ ht v hv =>
    ⟨projectedC_nonneg P _ _ hv, (h (j + 1) (by omega) ht).c (by omega) v hv⟩
  have hw := cross_green_weight hk hl rfl
  have hw' := (cross_mirror hw (projectedB P g) (projectedB P g)).1
  have hv := cross_projected_green P (by omega : 1 ≤ g) hk hl rfl
  dsimp only at hv
  have hr := bm_bound he hw hb
  have hr' := bm_bound he hw' hb
  have hs := wm_bound he hw hu
  obtain ⟨ha₀, ha₁⟩ := mid_crossDB_bounds P hg hw
  obtain ⟨hb₀, hb₁⟩ := mid_crossDB_bounds P hg hw'
  obtain ⟨hc₀, hc₁⟩ := mid_crossCC_bounds P hg hw hc
  obtain ⟨hl', hu'⟩ := scaled he hd
  constructor
  · linarith only [ha₀, hb₀, hc₁, hr, hr', hs, hv, hl', ha]
  linarith only [ha₁, hb₁, hc₀, hr, hr', hv, hu', ha]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop.Mid
