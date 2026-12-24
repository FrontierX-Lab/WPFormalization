import Papers.WP.Proof.Analysis.Painleve.CCH.ActualOriginalInverseFlowBlock

/-! Geometric guards at an actual old endpoint and for a new actual-return prefix. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveLongerBlock
open Complex Set Filter Metric MeasureTheory Finset
open PainleveGlobalSlowFlow PainleveOriginalBulkQ PainleveBulkSchwarzPhase
open PainleveBulkAdiabatic PainleveGlobalPeriods PainleveFiniteBulk PainleveCompactReturn
open PainleveNearZeroReturn PainlevePositivePrefix PainlevePositiveSuffix PainleveCriticalSegment
open PainleveNativeElliptic PainleveNote9FullDomain PainleveNativeActual PainleveNativeEnergy
open PainleveOriginalContour PainleveInitialMatching
open scoped _root_.Topology NNReal

def restartInner (ζ : ℝ) : Set ℂ :=
  {s | 5 * ζ / 8 ≤ s.im ∧ s.im ≤ 19 * ζ / 8 ∧ |s.re| ≤ 19 * ζ / 8}

def restartRadius (ζ : ℝ) : ℝ := min (ζ / 16) (1 / 64)

lemma restartRadius_pos {ζ : ℝ} (hζ : 0 < ζ) : 0 < restartRadius ζ := by
  unfold restartRadius
  positivity

lemma restart_energy_guard {ζ r : ℝ} (hr : r ≤ ζ / 8) {s t : ℂ}
    (hs : s ∈ restartInner ζ) (ht : ‖t - s‖ ≤ r) : t ∈ bulkOuter ζ := by
  have hi := abs_le.mp ((Complex.abs_im_le_norm (t - s)).trans ht)
  have hre := abs_le.mp ((Complex.abs_re_le_norm (t - s)).trans ht)
  simp only [Complex.sub_im, Complex.sub_re] at hi hre
  have hsre := abs_le.mp hs.2.2
  refine ⟨by linarith [hs.1], by linarith [hs.2.1], abs_le.mpr ?_⟩
  constructor <;> linarith [hsre.1, hsre.2]

lemma restart_state_tube {ζ : ℝ} {s z : ℂ} (hs : s ∈ restartInner ζ)
    (hzlo : 3 / 4 ≤ ‖z‖) (hzhi : ‖z‖ ≤ 5 / 4)
    {v : PrefixState} (hv : ‖v‖ ≤ restartRadius ζ) :
    (slowState s z + v) 0 ∈ bulkOuter ζ ∧
      1 / 2 ≤ ‖(slowState s z + v) 1‖ ∧ ‖(slowState s z + v) 1‖ ≤ 2 := by
  have h₀ := (norm_le_pi_norm v 0).trans hv
  have h₁ := (norm_le_pi_norm v 1).trans hv
  have hζn : 0 ≤ ζ := by linarith [hs.1, hs.2.1]
  have hrζ : restartRadius ζ ≤ ζ / 8 :=
    (min_le_left _ _).trans (by linarith)
  have hr : restartRadius ζ ≤ 1 / 64 := min_le_right _ _
  refine ⟨restart_energy_guard hrζ hs ?_, ?_, ?_⟩
  · simpa only [slowState, Pi.add_apply, Matrix.cons_val_zero, add_sub_cancel_left] using h₀
  · change 1 / 2 ≤ ‖z + v 1‖
    have hh := norm_le_norm_add_norm_sub (z + v 1) z
    rw [add_sub_cancel_left] at hh
    linarith
  · change ‖z + v 1‖ ≤ 2
    exact (norm_add_le _ _).trans (by linarith)

lemma restart_prefix_guard {ζ d V T R ρ : ℝ} (hζ : 0 < ζ) (hV : 0 < V)
    (hR : 0 < R) (hρ : 0 < ρ) (hTρ : 2 * T ≤ ρ) (hRρ : 32 * (R + 2) ≤ ρ)
    (hdV : d * V ≤ restartRadius ζ / 8) {y u : ℂ}
    (hylo : 3 * ρ / 4 ≤ ‖y‖) (hyhi : ‖y‖ ≤ 5 * ρ / 4)
    (hiy : y.im ≤ -ρ / 16) (hs : upperEnergy y ∈ restartInner ζ)
    (hou : OrdinaryUpperEntrance u) (k : ℕ) (hk : (k : ℝ) ≤ d * ρ)
    (hX : ‖u - y‖ ≤ k * V) (hS : ‖upperEnergy u - upperEnergy y‖ ≤ 2 * k * V / ρ) :
    CompactAdmissible ζ T R u ∧ ρ / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 2 * ρ ∧ u.im ≤ -ρ / 32 := by
  have hr : restartRadius ζ ≤ 1 / 64 := min_le_right _ _
  have hrζ : restartRadius ζ ≤ ζ / 16 := min_le_left _ _
  have hkV : (k : ℝ) * V ≤ restartRadius ζ * ρ / 8 := by
    have hh := mul_le_mul_of_nonneg_right hk hV.le
    have hi := mul_le_mul_of_nonneg_right hdV hρ.le
    nlinarith
  have hdisp : ‖u - y‖ ≤ ρ / 512 := hX.trans (by nlinarith)
  have hnormlo : ρ / 2 ≤ ‖u‖ := by
    have hh := norm_le_norm_add_norm_sub u y
    linarith
  have hnormhi : ‖u‖ ≤ 2 * ρ := by
    have hh := norm_le_norm_add_norm_sub y u
    rw [norm_sub_rev] at hh
    linarith
  have him : u.im ≤ -ρ / 32 := by
    have hh := (abs_le.mp ((Complex.abs_im_le_norm (u - y)).trans hdisp)).2
    simp only [Complex.sub_im] at hh
    linarith
  have henergy : upperEnergy u ∈ bulkOuter ζ := by
    apply restart_energy_guard (by linarith : ζ / 8 ≤ ζ / 8) hs
    apply hS.trans
    apply (div_le_iff₀ hρ).mpr
    nlinarith
  exact ⟨⟨henergy, by linarith, by linarith, hou⟩, hnormlo, hnormhi, him⟩

theorem actual_restart_prefix_bounds {ζ d V T R C ρ : ℝ} (hζ : 0 < ζ)
    (hV : 0 < V) (hR : 0 < R) (hρ : 0 < ρ)
    (hTρ : 2 * T ≤ ρ) (hRρ : 32 * (R + 2) ≤ ρ)
    (hdV : d * V ≤ restartRadius ζ / 8) (next : ℂ → ℂ)
    (hn : ∀ u, CompactAdmissible ζ T R u → ActualCompactStep C u (next u) ∧
      ‖next u - u‖ ≤ V ∧ ‖upperEnergy (next u) - upperEnergy u‖ ≤ V / ‖u‖)
    {y : ℂ} (hylo : 3 * ρ / 4 ≤ ‖y‖) (hyhi : ‖y‖ ≤ 5 * ρ / 4)
    (hiy : y.im ≤ -ρ / 16) (hs : upperEnergy y ∈ restartInner ζ)
    (hoy : OrdinaryUpperEntrance y) (m : ℕ) (hm : (m : ℝ) ≤ d * ρ) :
    (∀ k ≤ m, OrdinaryUpperEntrance (compactOrbit next y k) ∧
      ‖compactOrbit next y k - y‖ ≤ k * V ∧
      ‖upperEnergy (compactOrbit next y k) - upperEnergy y‖ ≤ 2 * k * V / ρ) ∧
    (∀ k ≤ m, CompactAdmissible ζ T R (compactOrbit next y k) ∧
      ρ / 2 ≤ ‖compactOrbit next y k‖ ∧ ‖compactOrbit next y k‖ ≤ 2 * ρ ∧
        (compactOrbit next y k).im ≤ -ρ / 32) ∧
    (∀ k < m, ActualCompactStep C (compactOrbit next y k) (compactOrbit next y (k + 1))) := by
  have hb : ∀ k ≤ m, OrdinaryUpperEntrance (compactOrbit next y k) ∧
      ‖compactOrbit next y k - y‖ ≤ k * V ∧
      ‖upperEnergy (compactOrbit next y k) - upperEnergy y‖ ≤ 2 * k * V / ρ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨hoy, by simp [compactOrbit], by simp [compactOrbit]⟩
    | succ k ih =>
      intro hkm
      obtain ⟨ho, hX, hS⟩ := ih (by omega)
      have hk : (k : ℝ) ≤ d * ρ :=
        (show (k : ℝ) ≤ (m : ℝ) by exact_mod_cast (show k ≤ m by omega)).trans hm
      obtain ⟨hg, hlo, _hhi, _him⟩ := restart_prefix_guard hζ hV hR hρ hTρ hRρ hdV
        hylo hyhi hiy hs ho k hk hX hS
      obtain ⟨hst, hdx, hds⟩ := hn _ hg
      rw [compactOrbit_succ]
      refine ⟨hst.ordinary, ?_, ?_⟩
      · have hh := norm_add_le (next (compactOrbit next y k) - compactOrbit next y k)
          (compactOrbit next y k - y)
        rw [sub_add_sub_cancel] at hh
        push_cast
        linarith
      · have hh := norm_add_le
          (upperEnergy (next (compactOrbit next y k)) - upperEnergy (compactOrbit next y k))
          (upperEnergy (compactOrbit next y k) - upperEnergy y)
        rw [sub_add_sub_cancel] at hh
        have hp : 0 < ‖compactOrbit next y k‖ := lt_of_lt_of_le (by positivity) hlo
        have hfrac : V / ‖compactOrbit next y k‖ ≤ 2 * V / ρ := by
          apply (div_le_iff₀ hp).mpr
          have heq : 2 * V / ρ * (ρ / 2) = V := by field_simp
          calc
            V = 2 * V / ρ * (ρ / 2) := heq.symm
            _ ≤ 2 * V / ρ * ‖compactOrbit next y k‖ := by gcongr
        calc
          _ ≤ 2 * V / ρ + 2 * (k : ℝ) * V / ρ := by linarith
          _ = _ := by push_cast; ring
  refine ⟨hb, ?_, ?_⟩
  · intro k hk
    exact restart_prefix_guard hζ hV hR hρ hTρ hRρ hdV hylo hyhi hiy hs (hb k hk).1 k
      ((show (k : ℝ) ≤ (m : ℝ) by exact_mod_cast hk).trans hm) (hb k hk).2.1 (hb k hk).2.2
  · intro k hk
    have hkm : k ≤ m := by omega
    have hg := restart_prefix_guard hζ hV hR hρ hTρ hRρ hdV hylo hyhi hiy hs (hb k hkm).1 k
      ((show (k : ℝ) ≤ (m : ℝ) by exact_mod_cast hkm).trans hm)
      (hb k hkm).2.1 (hb k hkm).2.2
    simpa only [compactOrbit_succ] using (hn _ hg.1).1

/-- The old actual endpoint satisfies the restart geometry, rather than assuming it. -/
theorem actual_old_endpoint_restart {ζ a C K B : ℝ} (hζ : 0 < ζ) {next : ℂ → ℂ}
    {x : ℂ} (hx : 0 < ‖x‖) (hix : x.im ≤ -‖x‖ / 4)
    (hs : upperEnergy x ∈ fixedBulkCompact ζ) {f : PrefixSpace}
    (hb : IsActualAdiabaticBlock ζ a C K B next x f)
    (herr : K / ‖x‖ ≤ restartRadius ζ) {k : ℕ} (hk : k ≤ macroCount a ‖x‖) :
    upperEnergy (compactOrbit next x k) ∈ restartInner ζ ∧
      3 * ‖x‖ / 4 ≤ ‖compactOrbit next x k‖ ∧
      ‖compactOrbit next x k‖ ≤ 5 * ‖x‖ / 4 ∧
      (compactOrbit next x k).im ≤ -‖x‖ / 16 ∧
      OrdinaryUpperEntrance (compactOrbit next x k) := by
  let y := compactOrbit next x k
  let U := compactScaledState ‖x‖ y
  let V := compactScaledState ‖x‖ x
  let W := slowTrajectory a V f ((k : ℝ) / ‖x‖)
  have hflow : ‖W - V‖ ≤ flowRadius ζ := unit_slow_tube hb.1 _
  have hshadow : ‖U - W‖ ≤ restartRadius ζ := (hb.2.2.2.2.1 k hk).trans herr
  have hd : ‖U - V‖ ≤ restartRadius ζ + flowRadius ζ := by
    have hh := norm_add_le (U - W) (W - V)
    rw [sub_add_sub_cancel] at hh
    exact hh.trans (add_le_add hshadow hflow)
  have hE : ‖upperEnergy y - upperEnergy x‖ ≤ restartRadius ζ + flowRadius ζ :=
    (norm_le_pi_norm (U - V) 0).trans hd
  have hZ : ‖y / (‖x‖ : ℂ) - x / (‖x‖ : ℂ)‖ ≤ restartRadius ζ + flowRadius ζ :=
    (norm_le_pi_norm (U - V) 1).trans hd
  have hrζ : restartRadius ζ + flowRadius ζ ≤ 5 * ζ / 16 := by
    dsimp only [restartRadius, flowRadius]
    linarith [min_le_left (ζ / 16) (1 / 64), min_le_left (ζ / 4) (1 / 8)]
  have hr : restartRadius ζ + flowRadius ζ ≤ 9 / 64 := by
    dsimp only [restartRadius, flowRadius]
    linarith [min_le_right (ζ / 16) (1 / 64), min_le_right (ζ / 4) (1 / 8)]
  have hz : ‖x / (‖x‖ : ℂ)‖ = 1 := by
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hx, div_self hx.ne']
  have hzlo : 3 / 4 ≤ ‖y / (‖x‖ : ℂ)‖ := by
    have hh := norm_le_norm_add_norm_sub (y / (‖x‖ : ℂ)) (x / (‖x‖ : ℂ))
    rw [hz] at hh
    linarith
  have hzhi : ‖y / (‖x‖ : ℂ)‖ ≤ 5 / 4 := by
    have hh := norm_le_norm_add_norm_sub (x / (‖x‖ : ℂ)) (y / (‖x‖ : ℂ))
    rw [hz, norm_sub_rev] at hh
    linarith
  have hlo : 3 * ‖x‖ / 4 ≤ ‖y‖ := by
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hx] at hzlo
    have hh := (le_div_iff₀ hx).mp hzlo
    linarith
  have hhi : ‖y‖ ≤ 5 * ‖x‖ / 4 := by
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hx] at hzhi
    have hh := (div_le_iff₀ hx).mp hzhi
    linarith
  have him : y.im ≤ -‖x‖ / 16 := by
    have hi := (abs_le.mp ((Complex.abs_im_le_norm _).trans hZ)).2
    simp only [Complex.sub_im, Complex.div_ofReal_im] at hi
    have hxI : x.im / ‖x‖ ≤ -1 / 4 := (div_le_iff₀ hx).mpr (by linarith)
    have hyI : y.im / ‖x‖ ≤ -1 / 16 := by linarith
    have hh := (div_le_iff₀ hx).mp hyI
    linarith
  refine ⟨?_, hlo, hhi, him, (hb.2.2.1 k hk).1⟩
  have hi := abs_le.mp ((Complex.abs_im_le_norm _).trans hE)
  have hre := abs_le.mp ((Complex.abs_re_le_norm _).trans hE)
  simp only [Complex.sub_im, Complex.sub_re] at hi hre
  have hsr := abs_le.mp hs.2.2
  refine ⟨by linarith [hs.1], by linarith [hs.2.1], abs_le.mpr ?_⟩
  constructor <;> linarith [hsr.1, hsr.2, hs.2.1]

end WP.Analysis.PainleveLongerBlock
