import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutVariableMass

/-! A positive smooth width can decay as rapidly as needed on the end of a height function. -/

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

namespace Width

def coeff (B : ℕ → ℝ) (n : ℕ) := (1 / 2 : ℝ) ^ n / (1 + |B n|)

def piece (B : ℕ → ℝ) (n : ℕ) (t : ℝ) :=
  coeff B n * Real.smoothTransition (n + 1 - t)

def taper (B : ℕ → ℝ) (t : ℝ) := ∑' n, piece B n t

theorem major (B : ℕ → ℝ) (n : ℕ) {R : ℝ} (hr : R ≤ 1 + |B n|) :
    coeff B n * R ≤ (1 / 2 : ℝ) ^ n := by
  have hp : 0 < coeff B n := by unfold coeff; positivity
  exact (mul_le_mul_of_nonneg_left hr hp.le).trans_eq (div_mul_cancel₀ _ (by positivity))

theorem piece_bound (B : ℕ → ℝ) (n : ℕ) (t : ℝ) {R : ℝ} (hp : 0 ≤ R)
    (hr : t ≤ n + 1 → R ≤ 1 + |B n|) : piece B n t * R ≤ (1 / 2 : ℝ) ^ n := by
  by_cases h : t ≤ n + 1
  · exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (show 0 ≤ coeff B n by unfold coeff; positivity)
        (Real.smoothTransition.le_one _)) hp) (major B n (hr h))
  rw [piece, Real.smoothTransition.zero_of_nonpos (by linarith : (n : ℝ) + 1 - t ≤ 0),
    mul_zero, zero_mul]
  positivity

theorem nonneg (B : ℕ → ℝ) (t : ℝ) (n : ℕ) : 0 ≤ piece B n t :=
  mul_nonneg (by unfold coeff; positivity) (Real.smoothTransition.nonneg _)

theorem summable (B : ℕ → ℝ) (t : ℝ) : Summable fun n => piece B n t := by
  apply Summable.of_nonneg_of_le (nonneg B t) _ (summable_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  intro n
  simpa only [mul_one] using piece_bound B n t zero_le_one
    (fun _ => le_add_of_nonneg_right (abs_nonneg _))

theorem positive (B : ℕ → ℝ) (t : ℝ) : 0 < taper B t := by
  obtain ⟨n, hn⟩ := exists_nat_gt t
  refine (summable B t).tsum_pos (nonneg B t) n ?_
  rw [piece, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (n : ℝ) + 1 - t),
    mul_one, coeff]
  positivity

theorem bounded (B : ℕ → ℝ) (t : ℝ) {R : ℝ} (hp : 0 ≤ R)
    (hr : ∀ n : ℕ, t ≤ n + 1 → R ≤ 1 + |B n|) : taper B t * R ≤ 2 := by
  rw [taper, ← (summable B t).tsum_mul_right]
  have h₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h₁ : (1 / 2 : ℝ) < 1 := by norm_num
  refine (((summable B t).mul_right R).tsum_le_tsum (fun n => piece_bound B n t hp (hr n))
    (summable_geometric_of_lt_one h₀ h₁)).trans ?_
  rw [tsum_geometric_of_lt_one h₀ h₁]
  norm_num

theorem finite_germ (B : ℕ → ℝ) {t : ℝ} {N : ℕ} (h : t < N) :
    taper B =ᶠ[𝓝 t] fun x => (∑ n ∈ Finset.range N, piece B n x) +
      ∑' n, coeff B (n + N) := by
  filter_upwards [gt_mem_nhds h] with x hx
  have he (n : ℕ) : piece B (n + N) x = coeff B (n + N) := by
    rw [piece, Real.smoothTransition.one_of_one_le, mul_one]
    push_cast
    linarith
  rw [taper, ← (summable B x).sum_add_tsum_nat_add N]
  simp_rw [he]

theorem piece_smooth (B : ℕ → ℝ) (n : ℕ) : ContDiff ℝ ∞ (piece B n) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem smooth (B : ℕ → ℝ) : ContDiff ℝ ∞ (taper B) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  obtain ⟨N, hN⟩ := exists_nat_gt t
  refine ContDiffAt.congr_of_eventuallyEq ?_ (finite_germ B hN)
  exact ((ContDiff.sum fun n _ => piece_smooth B n).add contDiff_const).contDiffAt

end Width

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
