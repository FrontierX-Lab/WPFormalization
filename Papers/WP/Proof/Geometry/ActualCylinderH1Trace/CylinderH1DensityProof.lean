import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.CylinderConvolvedApproximation
import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.CylinderBoundaryTrace
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.CylinderH1DensityTarget
import Mathlib.Analysis.SpecificLimits.Basic

/-! Original periodic weak H¹ data admit one approximation with both original boundary traces. -/

noncomputable section
set_option autoImplicit false

open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

private theorem norm_sub_triangle (μ : Measure Plane) (u v w : Plane → ℂ) :
    eLpNorm (u - w) 2 μ ≤ eLpNorm (u - v) 2 μ + eLpNorm (v - w) 2 μ := by
  rw [show u - w = (u - v) + (v - w) by abel]
  exact eLpNorm_add_le (by norm_num)

private theorem tendsto_through_approximants {μ : Measure Plane} {f : Plane → ℂ}
    {u v : ℕ → Plane → ℂ} {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0))
    (hv : Tendsto (fun n => eLpNorm (v n - f) 2 μ) atTop (𝓝 0))
    (h : ∀ n, eLpNorm (u n - v n) 2 μ ≤ ε n) :
    Tendsto (fun n => eLpNorm (u n - f) 2 μ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => ε n + eLpNorm (v n - f) 2 μ) atTop (𝓝 0) := by
    simpa only [zero_add] using hε.add hv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun n => (norm_sub_triangle μ (u n) (v n) f).trans (add_le_add_left (h n) _))

private theorem cylinderH1Cauchy_of_converges {lo hi : ℝ} {u : ℕ → Plane → ℂ}
    {f gx gy : Plane → ℂ} (h : cylinderH1Converges lo hi u f gx gy) :
    cylinderH1Cauchy lo hi u := by
  intro ε hε
  let D n := cylinderH1Distance lo hi (u n) (cylinderDX (u n)) (cylinderDY (u n)) f gx gy
  have hδ := ENNReal.ofReal_pos.mpr (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hδ))
  refine ⟨N, fun m n hm hn => ?_⟩
  have hD : cylinderH1Distance lo hi (u m) (cylinderDX (u m)) (cylinderDY (u m))
      (u n) (cylinderDX (u n)) (cylinderDY (u n)) ≤ D m + D n := by
    let μ := cylinderMeasure lo hi
    have hComp (a b c : Plane → ℂ) :
        eLpNorm (a - c) 2 μ ≤ eLpNorm (a - b) 2 μ + eLpNorm (c - b) 2 μ := by
      rw [eLpNorm_sub_comm c b 2 μ]
      exact norm_sub_triangle μ a b c
    dsimp only [D, cylinderH1Distance]
    exact (add_le_add (add_le_add (hComp _ f _) (hComp _ gx _)) (hComp _ gy _)).trans_eq (by ac_rfl)
  have hDm : D m < ENNReal.ofReal (ε / 2) := hN m hm
  have hDn : D n < ENNReal.ofReal (ε / 2) := hN n hn
  refine hD.trans_lt (lt_of_lt_of_eq (ENNReal.add_lt_add hDm hDn) ?_)
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

theorem periodic_cylinder_weak_h1_approximation {lo hi : ℝ} (h : lo < hi)
    {f gx gy : Plane → ℂ} (hf : WeakGradientOn (openCylinder lo hi) f gx gy)
    (hp : cylinderPeriodic f) (hpx : cylinderPeriodic gx) (hpy : cylinderPeriodic gy)
    (hfL : MemLp f 2 (cylinderMeasure lo hi)) (hxL : MemLp gx 2 (cylinderMeasure lo hi))
    (hyL : MemLp gy 2 (cylinderMeasure lo hi)) :
    ∃ seq : ℕ → Plane → ℂ, smoothCylinderSequence seq ∧ cylinderH1Converges lo hi seq f gx gy := by
  let c := (lo + hi) / 2
  have hc : c ∈ Ioo lo hi := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  let ε (n : ℕ) := (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n
  have hε (n : ℕ) : 0 < ε n := mul_pos (by norm_num) (pow_pos (by norm_num) _)
  have hε₁ (n : ℕ) : ε n ≤ 1 / 2 := by
    have h := pow_le_one₀ (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 : ℝ) / 2 ≤ 1 by norm_num)
      (n := n)
    dsimp [ε]
    nlinarith only [h]
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        (by norm_num)).const_mul (1 / 2 : ℝ)
  let s n := 1 - ε n
  have hs (n : ℕ) : s n ∈ Ico (1 / 2 : ℝ) 1 :=
    ⟨by dsimp [s]; linarith only [hε₁ n], sub_lt_self _ (hε n)⟩
  have hsI (n : ℕ) : s n ∈ Icc (1 / 2 : ℝ) 1 := ⟨(hs n).1, (hs n).2.le⟩
  have hslim : Tendsto s atTop (𝓝 1) := by
    simpa only [sub_zero] using hεlim.const_sub 1
  let A n := cylinderRadialCompression c (s n)
  let μ := cylinderMeasure lo hi
  choose u hu hpu hF hX hY using fun n =>
    exists_periodic_smooth_cylinder_approximation_at_compression h (hs n) hf hp hpx hpy hfL hxL hyL (hε n)
  have hF' := tendsto_eLpNorm_cylinderRadialCompression hc hslim hsI hfL
  have hX' := tendsto_eLpNorm_cylinderRadialCompression hc hslim hsI hxL
  have hY' := tendsto_eLpNorm_cylinderRadialCompression hc hslim hsI hyL
  have hXS : Tendsto (fun n => eLpNorm (s n • (gx ∘ A n) - gx) 2 μ) atTop (𝓝 0) := by
    have hT : Tendsto (fun n => ‖s n - 1‖ₑ) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, enorm_zero] using
        (continuous_enorm.tendsto ((1 : ℝ) - 1)).comp (hslim.sub_const 1)
    have hB : Tendsto (fun n => ‖s n - 1‖ₑ * eLpNorm gx 2 μ) atTop (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const hT (Or.inr hxL.eLpNorm_ne_top)
    have hlim : Tendsto (fun n => eLpNorm (gx ∘ A n - gx) 2 μ + ‖s n - 1‖ₑ * eLpNorm gx 2 μ)
        atTop (𝓝 0) := by simpa only [zero_add] using hX'.add hB
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    intro n
    dsimp only
    rw [show s n • (gx ∘ A n) - gx = s n • (gx ∘ A n - gx) + (s n - 1) • gx by
      rw [smul_sub (s n) (gx ∘ A n) gx, sub_smul (s n) (1 : ℝ) gx, one_smul]
      abel]
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ eLpNorm_const_smul_le)
    have hsNorm : ‖s n‖ₑ ≤ (1 : ℝ≥0∞) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one,
        Real.norm_of_nonneg (le_trans (by norm_num) (hs n).1)]
      exact ENNReal.ofReal_le_ofReal (hs n).2.le
    exact eLpNorm_const_smul_le.trans (by simpa only [one_mul] using mul_le_mul_left hsNorm _)
  have hεe : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hεlim
  have hA := tendsto_through_approximants hεe hF' hF
  have hB := tendsto_through_approximants hεe hXS hX
  have hC := tendsto_through_approximants hεe hY' hY
  exact ⟨u, fun n => ⟨hu n, hpu n⟩, by
    simpa only [cylinderH1Converges, cylinderH1Distance, zero_add] using (hA.add hB).add hC⟩

end WP.V5.Stage1.FermiCollar

namespace WP.V5.Stage1.FermiCollar.ApprovedClassical

open ClassicalTargets

theorem cylinder_h1_density_native : CylinderH1DensityTarget := by
  intro lo hi h f gx gy hw hp hpx hpy hf hx hy
  obtain ⟨seq, hs, hc⟩ := periodic_cylinder_weak_h1_approximation h hw hp hpx hpy hf hx hy
  obtain ⟨leftTrace, rightTrace, hL, hR, hLs, hRs⟩ :=
    cylinder_smooth_trace_l2 h seq hs (cylinderH1Cauchy_of_converges hc)
  exact ⟨leftTrace, rightTrace, hw, hp, hpx, hpy, hf, hx, hy, hL, hR, seq, hs, hc, hLs, hRs⟩

end WP.V5.Stage1.FermiCollar.ApprovedClassical
