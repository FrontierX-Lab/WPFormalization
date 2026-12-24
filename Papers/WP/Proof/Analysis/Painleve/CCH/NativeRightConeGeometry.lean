import Papers.WP.Proof.Analysis.Painleve.ActualNativeSmall

/-! Scaled disks and the actual original NativeSmall data on closed right
cones. No asymptotic expansion or classification is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveNativeAsymptotic
open Set Metric
open WP.External.PainleveAnalytic

def ConeDecay (m : ℕ) (f : ℂ → ℂ) : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
    ∀ z : ℂ, R ≤ ‖z‖ → c * ‖z‖ ≤ z.re → ‖f z‖ ≤ C / ‖z‖ ^ m

def ConeAnalytic (f : ℂ → ℂ) : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ R : ℝ, 0 < R ∧
    ∀ z : ℂ, R ≤ ‖z‖ → c * ‖z‖ ≤ z.re → AnalyticAt ℂ f z

lemma complex_polar (z : ℂ) : z = ray z.arg ‖z‖ := by
  rw [ray, mul_comm Complex.I (z.arg : ℂ), Complex.norm_mul_exp_arg_mul_I]

lemma rightCone_arg_bound {c : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hcone : c * ‖z‖ ≤ z.re) : |z.arg| ≤ Real.arccos c := by
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hr : c ≤ z.re / ‖z‖ := (le_div_iff₀ hnorm).mpr hcone
  calc
    |z.arg| = Real.arccos (z.re / ‖z‖) := by
      rw [← Complex.cos_arg hz, ← Real.cos_abs,
        Real.arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi z)]
    _ ≤ _ := Real.antitone_arccos hr

lemma rightCone_margin {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ε < Real.pi / 4 ∧ Real.arccos c ≤ Real.pi / 2 - 2 * ε := by
  let ε := min ((Real.pi / 2 - Real.arccos c) / 2) (Real.pi / 8)
  have harg : Real.arccos c < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hc
  refine ⟨ε, lt_min (by linarith) (by positivity), ?_, ?_⟩
  · have h := min_le_right ((Real.pi / 2 - Real.arccos c) / 2) (Real.pi / 8)
    dsimp [ε]
    linarith [Real.pi_pos]
  · have h := min_le_left ((Real.pi / 2 - Real.arccos c) / 2) (Real.pi / 8)
    dsimp [ε]
    linarith

lemma rightCone_nativeDomain (s : Side) {c ε R : ℝ} (hε : 0 < ε)
    (hmargin : Real.arccos c ≤ Real.pi / 2 - 2 * ε) {z : ℂ}
    (hz0 : z ≠ 0) (hR : R < ‖z‖) (hcone : c * ‖z‖ ≤ z.re) :
    z ∈ nativeDomain s ε R := by
  have ha := rightCone_arg_bound hz0 hcone
  have harg := Real.arccos_nonneg c
  refine ⟨‖z‖, z.arg, hR, ?_, ?_, complex_polar z⟩
  all_goals cases s <;> simp only [sideSign, one_mul, neg_one_mul] <;>
    linarith [(abs_le.mp ha).1, (abs_le.mp ha).2, Real.pi_pos]

theorem nativeSmall_cone_data (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h)
    (c : ℝ) (hc : 0 < c) (_hc1 : c < 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → c * ‖z‖ ≤ z.re →
      AnalyticAt ℂ h z ∧ deriv (deriv h) z + deriv h z / z - h z - (h z) ^ 2 / 2 -
        (392 / 625 : ℂ) / z ^ 4 = 0 := by
  obtain ⟨ε,hε,hεπ,hm⟩ := rightCone_margin hc
  obtain ⟨R,hR,ha⟩ := hn.analytic ε hε hεπ
  refine ⟨R + 1, by positivity, ?_⟩
  intro z hz hcone
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖z‖)
  have hd := rightCone_nativeDomain s (R := R) hε hm hz0 (by linarith) hcone
  exact ⟨ha z hd, hn.ode z ⟨ε,R,hε,hεπ,hR,hd⟩ (ha z hd)⟩

theorem nativeSmall_cone_analytic (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ConeAnalytic h := by
  intro c hc hc1
  obtain ⟨R,hR,hd⟩ := nativeSmall_cone_data s h hn c hc hc1
  exact ⟨R,hR,fun z hz hzcone => (hd z hz hzcone).1⟩

theorem nativeSmall_cone_decay (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ConeDecay 4 h := by
  intro c hc _hc1
  obtain ⟨ε,hε,hεπ,hm⟩ := rightCone_margin hc
  obtain ⟨C,R,hC,hR,hb⟩ := hn.right_decay ε hε (by linarith)
  refine ⟨C,R,hC,hR,?_⟩
  intro z hz hcone
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hR.trans_le hz)
  have ha := rightCone_arg_bound hz0 hcone
  have hh := hb ‖z‖ z.arg hz (by linarith)
  rw [← complex_polar z] at hh
  refine hh.trans_eq ?_
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_neg (norm_nonneg z)]
  norm_num [div_eq_mul_inv]

/-- A scaled disk in a closed right cone stays in a strictly wider right
cone, and its radius remains comparable to that of the center. -/
lemma rightCone_scaledDisk {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {z w : ℂ}
    (hz : c * ‖z‖ ≤ z.re) (hw : w ∈ closedBall z ((c / 4) * ‖z‖)) :
    ‖z‖ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ (3 / 2 : ℝ) * ‖z‖ ∧ (c / 2) * ‖w‖ ≤ w.re := by
  have hd : ‖w - z‖ ≤ (c / 4) * ‖z‖ := by
    simpa only [mem_closedBall, dist_eq_norm] using hw
  have hs : (c / 4) * ‖z‖ ≤ ‖z‖ / 2 := by
    have hh := mul_le_mul_of_nonneg_right (show c / 4 ≤ 1 / 2 by linarith) (norm_nonneg z)
    linarith
  have hlo := norm_sub_norm_le z w
  rw [norm_sub_rev] at hlo
  have hhi := norm_le_norm_sub_add w z
  have hre := Complex.abs_re_le_norm (w - z)
  simp only [Complex.sub_re] at hre
  have hcpos : 0 ≤ c / 2 := by positivity
  have hupper : ‖w‖ ≤ (3 / 2 : ℝ) * ‖z‖ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hupper hcpos
  exact ⟨by linarith, hupper, by linarith [(abs_le.mp (hre.trans hd)).1]⟩

end WP.Analysis.PainleveNativeAsymptotic
