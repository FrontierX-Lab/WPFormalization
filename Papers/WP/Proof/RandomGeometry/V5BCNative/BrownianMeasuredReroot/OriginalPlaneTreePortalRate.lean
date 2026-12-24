import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortalComplete
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeStoppedWindow

/-! A uniform geometric bound for failed tests in a fourth-power size window. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

open Flux Visibility

variable {K n j s N B : ℕ} {x U z : ℤ} {C c : ℝ}

def upperRate (c : ℝ) := max (c ^ (1 / 64 : ℝ)) (3 / 4)

theorem upperRate_bounds (hc : 0 < c) (hc' : c < 1) :
    0 ≤ upperRate c ∧ upperRate c < 1 :=
  ⟨le_trans (by norm_num : (0 : ℝ) ≤ 3 / 4) (le_max_right _ _),
   max_lt (Real.rpow_lt_one hc.le hc' (by norm_num)) (by norm_num)⟩

theorem layer_power (hc : 0 < c) (hc' : c < 1) (j : ℕ) :
    c ^ layerCount j ≤ upperRate c ^ j := by
  refine le_trans ?_ (pow_le_pow_left₀ (Real.rpow_nonneg hc.le _) (le_max_left _ _) j)
  rw [← Real.rpow_mul_natCast hc.le, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_ge hc hc'.le
  have ht : j ≤ layerCount j * 64 := by unfold layerCount; omega
  have hv : (j : ℝ) ≤ (layerCount j : ℝ) * 64 := by exact_mod_cast ht
  linarith

theorem window_penalty (hK : 0 < K) (hn : 0 < n) (hs : (s : ℝ) ≤ C * K * n * (3 / 4) ^ j)
    (hx : 0 ≤ x) (hN : 0 < N) (hsize : (N : ℝ) ≤ C * x)
    (hC : 0 < C) (hc : 0 < c) (hc' : c < 1) :
    (2 * c ^ layerCount j + 8 * s / (K * n : ℝ)) * hitMass x ≤
      ((2 + 8 * C) * (4 * C ^ 2)) * upperRate c ^ j / (N : ℝ) ^ 2 := by
  have h₁ : 8 * s / (K * n : ℝ) ≤ 8 * C * upperRate c ^ j := by
    rw [div_le_iff₀ (by positivity : 0 < (K * n : ℝ))]
    have h₀ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (show 3 / 4 ≤ upperRate c from le_max_right _ _) j
    have ht := hs.trans (mul_le_mul_of_nonneg_left h₀ (by positivity))
    linarith
  have h₂ : 2 * c ^ layerCount j + 8 * s / (K * n : ℝ) ≤
      (2 + 8 * C) * upperRate c ^ j := by linarith [layer_power hc hc' j]
  have h₃ := hit_window hx hN (show (N : ℝ) ≤ C * (x + 1) by linarith)
  have h₄ := (upperRate_bounds hc hc').1
  exact (mul_le_mul h₂ h₃ (hit_nonneg _) (by positivity)).trans_eq (by ring)

theorem lost_window (S : ∀ m, Finset (PlaneLabelledTree m))
    (hK : 0 < K) (hn : 0 < n) (hU : 5000000 ≤ U) (hs : s ≤ K * n) (hx : x = -z - s)
    (hw : ∀ m ∈ window N, ∀ t ∈ S m, floorLabel (originalPlaneSpatialTree t) x ≤ 0 ∧
      ∃ (hm : 0 < m) (right : Bool), ∀ i < layerCount j,
        ¬Gate (originalPlaneLabelledTreeContour hm t).contour (2 * m)
          right z s (64 * stepHeight K n i) B (z + s + U * levels K n i)) :
    ∑ m ∈ window N, sizeMass m * treeFrequency (S m) ≤
      amount (lost K n B s U (layerCount j) x) := by
  have hS (m : ℕ) (hm : m ∈ window N) (t : PlaneLabelledTree m) (ht : t ∈ S m) :
      lost K n B s U (layerCount j) x (originalPlaneSpatialTree t) := by
    obtain ⟨h₀, hm', right, h₁⟩ := hw m hm t ht
    exact lost_of_no_gate hm' t hK hn hU hs hx h₀ h₁
  rw [tree_window S (window N) _ hS]
  exact (marked_sum _).summable.sum_le_tsum _ fun t _ => marked_nonneg _ t

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
