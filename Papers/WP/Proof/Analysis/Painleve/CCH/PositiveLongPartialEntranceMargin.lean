import Papers.WP.Proof.Analysis.Painleve.CCH.PositiveLongPartialZeroBoundary
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualEntrancePrincipalLogMatching

noncomputable section
namespace WP.Analysis.PainleveLongPartial
open Complex Set Filter Metric
open WP.Analysis.PainleveEntranceEnergy WP.Analysis.PainleveLogEntrance
open WP.Analysis.PainleveBorel WP.Analysis.PainleveNativeEnergy
open WP.Analysis.PainleveNote9FullDomain WP.Analysis.PainleveOriginalContour
open scoped Topology

/-- The coefficient is the SAME actual entrance energy coefficient, not a new normalization. -/
theorem positiveLongPartial_critical_gap :
    entranceEnergyCoefficient - 2 * positiveLongPartial false 0 3 (1 / 4) = (48 / 5 : ℂ) := by
  rw [positiveLongPartial_zero_critical]
  unfold entranceEnergyCoefficient
  ring

lemma critical_gap_joint_limit :
    Tendsto (fun v : ℂ × ℝ => entranceEnergyCoefficient -
      2 * positiveLongPartial false v.1 3 v.2)
      (𝓝[partialUpperDomain] ((0 : ℂ), (1 / 4 : ℝ))) (𝓝 (48 / 5 : ℂ)) := by
  have hh := (positiveLongPartial_zero_joint (by norm_num :
    (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1)).const_mul (2 : ℂ) |>.const_sub entranceEnergyCoefficient
  rw [positiveLongPartial_critical_gap] at hh
  exact hh

/-- A genuine common static margin near the true critical point on the same long segment. -/
theorem critical_gap_joint_margin :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℂ, s ∈ note9FullDomain → ‖s‖ < δ →
      ∀ p : ℝ, p ∈ Icc (0 : ℝ) 1 → |p - 1 / 4| < δ →
        (24 / 5 : ℝ) < (entranceEnergyCoefficient - 2 * positiveLongPartial false s 3 p).re ∧
        (24 / 5 : ℝ) ≤ ‖entranceEnergyCoefficient - 2 * positiveLongPartial false s 3 p‖ := by
  have hre : Tendsto (fun v : ℂ × ℝ =>
      (entranceEnergyCoefficient - 2 * positiveLongPartial false v.1 3 v.2).re)
      (𝓝[partialUpperDomain] ((0 : ℂ), (1 / 4 : ℝ))) (𝓝 (48 / 5 : ℝ)) := by
    simpa [Function.comp_def] using
      Complex.continuous_re.continuousAt.tendsto.comp critical_gap_joint_limit
  have hh := hre.eventually_const_lt (by norm_num : (24 / 5 : ℝ) < 48 / 5)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.mp hh
  refine ⟨δ, hδ, ?_⟩
  intro s hs hsn p hp hpn
  have hd : dist (s, p) ((0 : ℂ), (1 / 4 : ℝ)) < δ := by
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, Real.dist_eq]
    exact ⟨hsn, hpn⟩
  have hv := hb ⟨hd, hs, hp⟩
  exact ⟨hv, hv.le.trans (Complex.re_le_norm _)⟩

lemma critical_gap_perturbed_margin {δ : ℝ} (_hδ : 0 < δ)
    (hb : ∀ s : ℂ, s ∈ note9FullDomain → ‖s‖ < δ →
      ∀ p : ℝ, p ∈ Icc (0 : ℝ) 1 → |p - 1 / 4| < δ →
        (24 / 5 : ℝ) < (entranceEnergyCoefficient - 2 * positiveLongPartial false s 3 p).re ∧
        (24 / 5 : ℝ) ≤ ‖entranceEnergyCoefficient - 2 * positiveLongPartial false s 3 p‖)
    {a s : ℂ} (ha : ‖a - entranceEnergyCoefficient‖ < 12 / 5)
    (hs : s ∈ note9FullDomain) (hsn : ‖s‖ < δ) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hpn : |p - 1 / 4| < δ) :
    (12 / 5 : ℝ) < (a - 2 * positiveLongPartial false s 3 p).re ∧
      (12 / 5 : ℝ) ≤ ‖a - 2 * positiveLongPartial false s 3 p‖ := by
  have he := (hb s hs hsn p hp hpn).1
  have hr := (abs_le.mp (Complex.abs_re_le_norm (a - entranceEnergyCoefficient))).1
  have hg : (a - 2 * positiveLongPartial false s 3 p).re =
      (a - entranceEnergyCoefficient).re +
        (entranceEnergyCoefficient - 2 * positiveLongPartial false s 3 p).re := by
    simp only [Complex.sub_re]
    ring
  have hv : (12 / 5 : ℝ) < (a - 2 * positiveLongPartial false s 3 p).re := by
    rw [hg]
    linarith
  exact ⟨hv, hv.le.trans (Complex.re_le_norm _)⟩

/-- One original actual entrance producer supplies the nearby coefficient and energy. -/
theorem exists_actual_entrance_critical_margin :
    ∃ w x : ℕ → ℂ, ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      (∀ n : ℕ, x n = windowPoint n (w n)) ∧ Tendsto w atTop (𝓝 entryCenter) ∧
      ∀ n : ℕ, N ≤ n → AnalyticAt ℂ (actualNativeSolution .upper) (x n) ∧
        actualNativeSolution .upper (x n) = -4 ∧ actualNativeEnergy .upper (x n) ∈ note9FullDomain ∧
        ∀ p : ℝ, p ∈ Icc (0 : ℝ) 1 → |p - 1 / 4| < δ →
          (12 / 5 : ℝ) < (x n * actualNativeEnergy .upper (x n) -
            2 * positiveLongPartial false (actualNativeEnergy .upper (x n)) 3 p).re ∧
          (12 / 5 : ℝ) ≤ ‖x n * actualNativeEnergy .upper (x n) -
            2 * positiveLongPartial false (actualNativeEnergy .upper (x n)) 3 p‖ := by
  obtain ⟨w, x, N₀, hx, _, hroot, hw, _, _, he, _, _⟩ := exists_actual_entrance_assumption24
  have hxeq : x = (fun n => windowPoint n (w n)) := funext hx
  subst x
  obtain ⟨δ, hδ, hb⟩ := critical_gap_joint_margin
  have hs0 := PainleveInitialMatching.actual_energy_zero w hw
  have hsn : Tendsto (fun n => ‖actualNativeEnergy .upper (windowPoint n (w n))‖)
      atTop (𝓝 (0 : ℝ)) := by simpa using hs0.norm
  have hclose : Tendsto (fun n => ‖windowPoint n (w n) *
      actualNativeEnergy .upper (windowPoint n (w n)) - entranceEnergyCoefficient‖)
      atTop (𝓝 (0 : ℝ)) := by simpa using (he.sub_const entranceEnergyCoefficient).norm
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((((hsn.eventually_lt_const hδ).and
      (hsn.eventually_lt_const (by norm_num : (0 : ℝ) < 21 / 4))).and
      (PainleveInitialMatching.actual_energy_eventually_upper w hw)).and
      (hclose.eventually_lt_const (by norm_num : (0 : ℝ) < 12 / 5))).and
      (eventually_ge_atTop N₀))
  refine ⟨w, _, N, δ, hδ, (fun _ => rfl), hw, ?_⟩
  intro n hn
  obtain ⟨⟨⟨⟨hsmall, hnorm⟩, him⟩, hcoeff⟩, hn₀⟩ := hN n hn
  have hD : actualNativeEnergy .upper (windowPoint n (w n)) ∈ note9FullDomain := ⟨him, hnorm⟩
  refine ⟨(hroot n hn₀).1, (hroot n hn₀).2, hD, ?_⟩
  intro p hp hpn
  exact critical_gap_perturbed_margin hδ hb hcoeff hD hsmall hp hpn

end WP.Analysis.PainleveLongPartial
