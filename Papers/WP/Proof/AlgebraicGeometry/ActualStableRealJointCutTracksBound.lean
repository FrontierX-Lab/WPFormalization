import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTracks

/-! The volume estimate needs the determinant identity, including at critical points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

namespace Surgery


variable {a : ℝ} {x : RealModel d} {μ δ : RealModel d → ℝ} {θ : RealModel d → Alt d 1}
  {H : RealModel d → Alt d 2} {Ω : Alt d 2}

theorem Tracks.inner (h : Tracks a μ θ H Ω x) (hh : ContDiffAt ℝ ∞ δ x) (hp : 0 < δ x) (ha : μ x
  + δ x < a) :
    liouville (Ω + turn a μ δ θ H x) = 0 := by
  rw [h (by linarith) δ hh hp, (correction_exact hp ha).2, edge,
    slope_right ((one_lt_div hp).mpr (by linarith)), zero_smul, one_zero,
    zero_mul, add_zero, sub_self, zero_add]

theorem Tracks.bound (h : Tracks a μ θ H Ω x) (hh : ContDiffAt ℝ ∞ δ x) (hp : 0 < δ x) {C D B b : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 1 ≤ B)
    (hd : ∀ s, ‖widthSlope s‖ ≤ D) (hb : ∀ a δ t, ‖factor a δ t‖ ≤ B)
    (hs : δ x * angleSize a μ θ H x ≤ a) (hq : ‖fderiv ℝ δ x‖ * angleSize a μ θ H x ≤ C)
    (ht : 0 ≤ b) (hΩ : ∀ Z : Alt d 2, ‖Z‖ ≤ a + 2 * D * C → ‖liouville (Ω + Z)‖ ≤ b) :
    ‖liouville (Ω + turn a μ δ θ H x)‖ ≤ (B + 2) * b := by
  rcases le_or_gt a (μ x) with hx | hx
  · rw [turn_zero θ H hp hx]
    exact (hΩ _ (by rw [norm_zero]; positivity)).trans
      (le_mul_of_one_le_left ht (by linarith))
  rcases lt_or_ge (μ x + δ x) a with hu | hu
  · rw [h.inner hh hp hu, norm_zero]
    positivity
  have hl := div_pos (sub_pos.mpr hx) hp
  have hu' : (a - μ x) / δ x ≤ 1 := (div_le_one hp).mpr (by linarith)
  have hk : ‖correction a (δ x) (μ x)‖ ≤ δ x := by
    unfold correction ramp
    rw [Real.norm_of_nonneg (mul_nonneg hp.le
      (mul_nonneg hl.le (Real.smoothTransition.nonneg _)))]
    exact mul_le_of_le_one_right hp.le ((mul_le_of_le_one_right hl.le
      (Real.smoothTransition.le_one _)).trans hu')
  rw [angleSize, ite_eq_left hx] at hs hq
  let Z := correction a (δ x) (μ x) • H x
  have hz : ‖Z‖ ≤ a := by
    unfold Z
    rw [norm_smul]
    exact (mul_le_mul hk (le_add_of_nonneg_left (norm_nonneg (θ x))) (norm_nonneg _) hp.le).trans hs
  have he : ‖edge a μ δ θ x‖ ≤ 2 * D * C :=
    edge_le hD hd ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
      (norm_nonneg _)).trans hq) μ a
  have hb₁ := hΩ Z (hz.trans (le_add_of_nonneg_right (by positivity)))
  have hb₂ := hΩ _ ((norm_add_le _ _).trans (add_le_add hz he))
  rw [← add_assoc] at hb₂
  rw [h hx δ hh hp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, add_mul, two_mul b]
  exact add_le_add (mul_le_mul (hb _ _ _) hb₁ (norm_nonneg _) (by linarith))
    ((norm_sub_le _ _).trans (add_le_add hb₂ hb₁))

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
