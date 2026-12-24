import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.CentralTruncation
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.CentralPowers

set_option autoImplicit false
noncomputable section
namespace WP.V5.DenseGeometry.CentralBridge
open Set Analysis WP.TightSeparating WP.V5.Stage1.StableEnvelope

/-- The fixed point xc/e is genuinely subcritical. -/
lemma compact_point_mem : xCritical * Real.exp (-1) ∈ Ico (0 : ℝ) xCritical := by
  constructor
  · exact mul_nonneg xCritical_pos_parameter.le (Real.exp_pos _).le
  · simpa only [mul_one] using mul_lt_mul_of_pos_left
      (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)) xCritical_pos_parameter

/-- The full original compact-tilt estimate, uniformly over every stable
positive marking. The actual positive series is compared to the SAME xc/e. -/
theorem compact_bound (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ico (0 : ℝ) xCritical,
      ∀ h r : ℕ, 1 ≤ r → 1 ≤ complexity h r → ∀ theta ∈ Icc (0 : ℝ) 1,
      Real.exp (theta * (complexity h r : ℝ)) * markedF P h r (x * Real.exp (-1)) ≤
        C ^ (complexity h r) * (4 : ℝ)^(-(h : ℤ)) *
          Real.Gamma ((complexity h r : ℝ)+1) := by
  let z := xCritical * Real.exp (-1)
  have hz : z ∈ Ico (0 : ℝ) xCritical := compact_point_mem
  let Y := inverseY z
  have hY := inverseY_branch z hz
  obtain ⟨D,hD,henvelope⟩ := all_positive_marking_component_envelope P
  obtain ⟨C,hC,hpower⟩ := fixed_scale_bound D (Z Y) (r Y) hD
    (marked_Z_pos Y hY.1) (r_pos Y hY.1)
  refine ⟨C,hC,?_⟩
  intro x hx h r hr hd theta htheta
  have hs : Stable h r := by unfold Stable complexity at *;omega
  have hp : r ≤ 3 * complexity h r := by unfold complexity at *;omega
  have htilt : x * Real.exp (-1) ≤ z :=
    mul_le_mul_of_nonneg_right hx.2.le (Real.exp_pos _).le
  have hy : x * Real.exp (-1) ∈ Ico (0 : ℝ) xCritical :=
    ⟨mul_nonneg hx.1 (Real.exp_pos _).le,htilt.trans_lt hz.2⟩
  have hm := marked_mono P h r hr hs _ z hy hz htilt
  have hb := henvelope h r hr hs Y hY.1
  rw [hY.2] at hb
  have hn := mul_le_mul_of_nonneg_left
    (hpower (complexity h r) r hd hp theta htheta)
    (show (0 : ℝ) ≤ (4 : ℝ)⁻¹^h by positivity)
  calc
    _ ≤ Real.exp (theta * (complexity h r : ℝ)) * markedF P h r z :=
      mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
    _ ≤ Real.exp (theta * (complexity h r : ℝ)) * (D * componentScale h r Y) :=
      mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ ≤ _ := by
      convert hn using 1 <;> simp only [componentScale,zpow_neg,zpow_natCast,inv_pow] <;> ring

end WP.V5.DenseGeometry.CentralBridge
