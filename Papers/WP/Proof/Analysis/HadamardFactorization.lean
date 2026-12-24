import Papers.WP.Proof.Analysis.HadamardConvergence
import Papers.WP.Proof.Analysis.HadamardFiniteRoots
import Papers.WP.Proof.Analysis.HadamardCorrection
import Papers.WP.Proof.Analysis.HadamardBlaschkeLog

/-! Genus-zero Hadamard factorization from the exact square-root growth bound.
Finite Blaschke normalization and Borel–Carathéodory identify the entire product. -/
noncomputable section
namespace WP.Analysis
open Metric Complex Filter
open scoped Topology
set_option maxHeartbeats 1200000

/-- The complete original Hadamard specialization, with its exact complex
range, simple-zero enumeration, and unconditional product normalization. -/
theorem hadamard_genus_zero_of_sqrt_growth_proved
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hzero : f 0 ≠ 0)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hgrowth : ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (B * Real.sqrt ‖z‖))
    (roots : ℕ → ℂ) (hinj : Function.Injective roots)
    (hroots : ∀ z : ℂ, f z = 0 ↔ ∃ n, z = roots n)
    (hsimple : ∀ n, deriv f (roots n) ≠ 0) :
    ∀ z : ℂ, HasProd (fun n => 1 - z / roots n) (f z / f 0) := by
  classical
  have hroot (n : ℕ) : f (roots n) = 0 := (hroots _).mpr ⟨n, rfl⟩
  have hne (n : ℕ) : roots n ≠ 0 := by
    intro h
    exact hzero (h ▸ hroot n)
  have hsum := sqrt_growth_roots_reciprocal_summable f hf hzero A B hA hB
    hgrowth roots hinj hroot hsimple
  obtain ⟨C, hC, hcount⟩ := sqrt_growth_simple_roots_count f hf hzero A B hA hB
    hgrowth roots hinj hroot hsimple
  obtain ⟨L, hL, hlogs⟩ := sqrt_growth_exists_blaschke_log f hf hzero A B hA hB hgrowth
  choose R hRlo hRhi hRavoid using fun k : ℕ => exists_root_free_radius roots ((k : ℝ) + 1)
  have hRone (k : ℕ) : 1 ≤ R k := by linarith [Nat.cast_nonneg (α := ℝ) k, hRlo k]
  have hRpos (k : ℕ) : 0 < R k := lt_of_lt_of_le (by norm_num) (hRone k)
  have hRtop : Tendsto R atTop atTop := by
    apply tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ)) (fun k => by linarith [hRlo k])
    exact tendsto_natCast_atTop_atTop
  have hboundary (k : ℕ) : ∀ z ∈ sphere (0 : ℂ) (R k), f z ≠ 0 := by
    intro z hz hfz
    obtain ⟨n, rfl⟩ := (hroots z).mp hfz
    exact hRavoid k n (mem_sphere_zero_iff_norm.mp hz)
  have hfinite (k : ℕ) : {n : ℕ | ‖roots n‖ < R k}.Finite := by
    apply (finite_roots_in_ball_of_sqrt_count roots C
      (fun s r hr hs => hcount r hr s hs) (R k) (hRone k)).subset
    intro n hn
    change ‖roots n‖ ≤ R k
    exact le_of_lt hn
  let s (k : ℕ) : Finset ℕ := (hfinite k).toFinset
  have hs (k n : ℕ) : n ∈ s k ↔ ‖roots n‖ < R k := by simp [s]
  have hsbound (k n : ℕ) (hn : n ∈ s k) : ‖roots n‖ ≤ R k := ((hs k n).mp hn).le
  have hscount (k : ℕ) : ((s k).card : ℝ) ≤ C * Real.sqrt (R k) :=
    hcount (R k) (hRone k) (s k) (hsbound k)
  have hstop : Tendsto s atTop atTop := by
    rw [atTop_finset_eq_iInf, tendsto_iInf]
    intro n
    rw [tendsto_principal]
    filter_upwards [hRtop.eventually (eventually_gt_atTop ‖roots n‖)] with k hk
    exact Finset.singleton_subset_iff.mpr ((hs k n).mpr hk)
  choose g h hdec hdiff hhzero hexp hbound using
    fun k => hlogs (R k) (hRone k) (hboundary k)
  intro z
  have hprod := genusZeroProduct_hasProd roots hsum z
  suffices heq : genusZeroProduct roots z = f z / f 0 by rwa [heq] at hprod
  by_cases hfz : f z = 0
  · rw [(genusZeroProduct_eq_zero_iff roots hne hsum z).mpr ((hroots z).mp hfz), hfz,
      zero_div]
  have hP : Tendsto (fun k => ∏ n ∈ s k, (1 - z / roots n)) atTop
      (𝓝 (genusZeroProduct roots z)) := hprod.comp hstop
  have hQ := blaschke_correction_tendsto_one roots s R C z hC.le hRpos hRtop hsbound hscount
  have hlogzero : Tendsto (fun k => h k z) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hb : ∀ᶠ k in atTop, ‖h k z‖ ≤ 4 * L * ‖z‖ / Real.sqrt (R k) := by
      filter_upwards [hRtop.eventually (eventually_gt_atTop (2 * ‖z‖ + 1))] with k hk
      have hz : z ∈ ball (0 : ℂ) (R k) := mem_ball_zero_iff.mpr (by linarith [norm_nonneg z])
      exact (hbound k z hz).trans (log_ball_bound_le_sqrt_rate L (R k) ‖z‖
        (L * Real.sqrt (R k)) hL.le (hRpos k) (norm_nonneg z) (by linarith) le_rfl)
    exact squeeze_zero' (Filter.Eventually.of_forall (fun k => norm_nonneg (h k z))) hb
      ((tendsto_log_ball_sqrt_majorant L ‖z‖).comp hRtop)
  have hE : Tendsto (fun k => Complex.exp (h k z)) atTop (𝓝 1) := by
    simpa only [Complex.exp_zero, Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp hlogzero
  have hid : (fun k => Complex.exp (h k z) * (∏ n ∈ s k, (1 - z / roots n))) =ᶠ[atTop]
      (fun k => (f z / f 0) *
        (∏ n ∈ s k, (1 - (starRingEnd ℂ) (roots n) * z / (R k : ℂ) ^ 2))) := by
    filter_upwards [hRtop.eventually (eventually_gt_atTop ‖z‖)] with k hk
    have hz : z ∈ ball (0 : ℂ) (R k) := mem_ball_zero_iff.mpr hk
    rw [hexp k z hz]
    exact finite_blaschke_normalized_identity f (g k) hf hzero roots hinj hroots hsimple
      (R k) (hRpos k) (hboundary k) (s k) (hs k) (hdec k) z hz hfz
  have heq := tendsto_nhds_unique ((hE.mul hP).congr' hid) (hQ.const_mul (f z / f 0))
  simpa only [one_mul, mul_one] using heq

end WP.Analysis
