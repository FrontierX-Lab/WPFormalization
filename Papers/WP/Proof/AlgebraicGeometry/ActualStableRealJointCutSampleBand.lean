import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSampleVariation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutJointLimit

/-! Curvature only contributes on the transition bands, with coefficients at most their widths. -/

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


open Set MeasureTheory
variable {κ X : Type} [Fintype κ] [MeasurableSpace X] {ν : Measure X}

theorem correction_bound {a δ t : ℝ} (hd : 0 < δ) (h : factor a δ t ≠ 0) :
    correction a δ t ∈ Icc 0 δ := by
  rcases le_or_gt a t with ht | ht
  · rw [(correction_zero hd ht).1]
    exact ⟨le_rfl, hd.le⟩
  have hl : 0 < (a - t) / δ := div_pos (sub_pos.mpr ht) hd
  have hu : (a - t) / δ ≤ 1 := le_of_not_gt fun h' => h
    (correction_exact hd (by linarith [(one_lt_div hd).mp h'] : t + δ < a)).2
  unfold correction ramp
  refine ⟨mul_nonneg hd.le (mul_nonneg hl.le (Real.smoothTransition.nonneg _)), ?_⟩
  exact mul_le_of_le_one_right hd.le ((mul_le_of_le_one_right hl.le
    (Real.smoothTransition.le_one _)).trans hu)

def small (a δ : κ → ℝ) (μ : κ → X → ℝ) (x : X) (i : κ) : ℝ :=
  min (δ i) (max 0 (correction (a i) (δ i) (μ i x)))

omit [Fintype κ] [MeasurableSpace X] in
theorem small_bound (a δ : κ → ℝ) (μ : κ → X → ℝ) (hδ : ∀ i, 0 < δ i)
    (x : X) (i : κ) : small a δ μ x i ∈ Icc 0 (δ i) :=
  ⟨le_min (hδ i).le (le_max_left _ _), min_le_left _ _⟩

omit [Fintype κ] in
theorem small_measurable (a δ : κ → ℝ) {μ : κ → X → ℝ} (hμ : ∀ i, Measurable (μ i)) :
    Measurable (small a δ μ) := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_const.min (measurable_const.max
    ((correction_smooth _ _).continuous.measurable.comp (hμ i)))

def band (a : κ → ℝ) (μ : κ → X → ℝ) (H : ℕ → X → κ → Alt d 2)
    (n : ℕ) (x : X) (i : κ) :=
  if μ i x ∈ Ico (a i / 2) (a i) then H n x i else 0

omit [MeasurableSpace X] in
theorem reduce_band (a δ : κ → ℝ) (μ : κ → X → ℝ)
    (hd : ∀ i, 0 < δ i) (hs : ∀ i, δ i ≤ a i / 2)
    (w : ℕ → X → ℝ) (Ω : ℕ → X → Alt d 2) (H : ℕ → X → κ → Alt d 2)
    (n : ℕ) (x : X) :
    mask a δ μ x * probe w Ω H n x (fun i => correction (a i) (δ i) (μ i x)) =
      mask a δ μ x * probe w Ω (band a μ H) n x (small a δ μ x) := by
  by_cases hz : mask a δ μ x = 0
  · rw [hz, zero_mul, zero_mul]
  have hn (i) : factor (a i) (δ i) (μ i x) ≠ 0 := by
    exact (Finset.prod_ne_zero_iff.mp hz) i (Finset.mem_univ _)
  unfold probe
  congr 4
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := correction_bound (hd i) (hn i)
  dsimp only
  rw [small, max_eq_right h.1, min_eq_right h.2]
  rcases le_or_gt (a i) (μ i x) with ha | ha
  · rw [(correction_zero (hd i) ha).1, zero_smul, zero_smul]
  have hl : a i / 2 ≤ μ i x := le_of_not_gt fun h' => hn i
    (correction_exact (hd i) (by linarith [hs i] : μ i x + δ i < a i)).2
  rw [band, ite_eq_left (show μ i x ∈ Ico (a i / 2) (a i) from ⟨hl, ha⟩)]

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
