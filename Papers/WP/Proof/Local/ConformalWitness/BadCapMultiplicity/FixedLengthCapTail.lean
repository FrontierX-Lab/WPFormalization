import Papers.WP.Proof.Local.ConformalWitness.BadCapMultiplicity.FixedCountLimit
import Papers.WP.Proof.Local.FiniteDensityLaw.W10
import Papers.WP.Proof.Coefficients.V5PlanarCapSeries.AnalyticUniform
import Papers.WP.Proof.Geometry.PlanarFirstMoment.Finiteness
import Papers.WP.Proof.RandomGeometry.GeneralPlanarTypeTail

/-! The omitted large-cusp part of the exact finite WP waist density,
uniformly small over any fixed physical length box. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

universe u v
open Set Filter MeasureTheory
open scoped Topology
namespace WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar WP.V5.Local.ParabolicMean WP.V5.Local.FiniteDensityLaw
open WP.V5.CoefficientsVolume.PlanarCap WP.V5.Stage1.LeadingLimit

/-- The literal large planar-side contribution after the first K possible
cusp counts, with each physical Jacobian and WP volume unchanged. -/
def finiteLargeCapWaistDensity (P : WP.PsiTheory) (g n K : ℕ) (L : ℝ) : ℝ :=
  ∑ k ∈ (Finset.range (n+1)).filter (fun k => K+2 ≤ k), prelimitCapWaistDensity P g n k L

theorem finiteLeadingWaistDensity_eq_small_add_large
    (P : WP.PsiTheory) (g n K : ℕ) (hK : K+1 ≤ n) (L : ℝ) :
    finiteLeadingWaistDensity P g n L =
      (∑ j ∈ Finset.range K, prelimitCapWaistDensity P g n (j+2) L) +
        finiteLargeCapWaistDensity P g n K L := by
  have hFull : finiteLeadingWaistDensity P g n L =
      ∑ k ∈ (Finset.range (n+1)).filter (fun k => 2 ≤ k), prelimitCapWaistDensity P g n k L := by
    unfold finiteLeadingWaistDensity planarCutDensity
    rw [Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs
    · unfold prelimitCapWaistDensity
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      have hk : ((k.factorial : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hk]
    · simp
  let s := (Finset.range (n+1)).filter (fun k => 2 ≤ k)
  let f (k : ℕ) := prelimitCapWaistDensity P g n k L
  have hLarge : s.filter (fun k => ¬ k < K + 2) =
      (Finset.range (n+1)).filter (fun k => K+2 ≤ k) := by
    ext k
    simp only [s, Finset.mem_filter, Finset.mem_range, not_lt]
    omega
  have hSmall : ∑ k ∈ s.filter (fun k => k < K+2), f k =
      ∑ j ∈ Finset.range K, f (j+2) := by
    symm
    refine Finset.sum_bij (fun j _ => j+2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      simp only [s, Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intro i _ j _ he
      omega
    · intro k hk
      simp only [s, Finset.mem_filter, Finset.mem_range] at hk
      exact ⟨k-2, Finset.mem_range.mpr (by omega), by omega⟩
  change finiteLeadingWaistDensity P g n L =
      (∑ j ∈ Finset.range K, f (j+2)) +
        ∑ k ∈ (Finset.range (n+1)).filter (fun k => K+2 ≤ k), f k
  rw [hFull, ← hSmall, ← hLarge, Finset.sum_filter_add_sum_filter_not]

private theorem limiting_cap_prefix_uniform (P : WP.PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (lam : ℝ) (hlam : 0 < lam) (L0 : ℝ) (hL0 : 0 ≤ L0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ L ∈ Icc 0 L0,
      |limitLeadingWaistDensity P G lam L - ∑ j ∈ Finset.range k, localCapWaistDensity P G lam j L| ≤ ε := by
  let x := localX lam
  have hx : x ∈ Ioo (0 : ℝ) WP.xCritical := by
    have h := (WP.Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1
    change WP.XR (WP.densityY lam) ∈ Ioo (0 : ℝ) WP.xCritical
    simpa only [show 2*(lam/2)=lam by ring] using h
  let a (L : ℝ) := lam/(areaDensity lam*localP*x)*L*boundaryProfile lam L
  have hY : WP.densityY lam ∈ Icc (0 : ℝ) WP.y₀ :=
    ⟨(WP.Analysis.densityY_spec lam hlam.le).1.1, (WP.Analysis.densityY_spec lam hlam.le).1.2.le⟩
  let c := lam/(areaDensity lam*localP*x)
  have hc : 0 ≤ c := div_nonneg hlam.le (by
    unfold areaDensity localP
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) hx.1.le)
  let C := 1 + c * L0 * Real.exp (L0/2)
  have hC : 0 < C := by
    dsimp only [C]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg hc hL0) (Real.exp_pos _).le)
  obtain ⟨N, hN⟩ := planar_cap_series_uniform_proof P G x L0 ⟨hx.1.le, hx.2⟩ hL0
    (ε / C) (div_pos hε hC)
  refine ⟨N, fun K hK L hL => ?_⟩
  have hX : ‖(x : ℂ)‖ ≤ x := by simp [abs_of_pos hx.1]
  let S := ∑ j ∈ Finset.range K, (wpVolume G 0 (j+3) (fun i => if i.val=j+2 then L else 0) : ℂ) *
    (x : ℂ)^(j+2)/((2*(Real.pi : ℂ)^2)^j*((j+2).factorial : ℂ))
  have hS : ‖S - planarCapSeries P G L x‖ ≤ ε / C := hN K hK x hX L hL
  have hDensity : limitLeadingWaistDensity P G lam L =
      a L * (planarCapSeries P G L x).re := by
    unfold limitLeadingWaistDensity positivePlanarDensity a areaDensity localP x localX boundaryProfile
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hPrefix : (∑ j ∈ Finset.range K, localCapWaistDensity P G lam j L) = a L * S.re := by
    unfold S
    rw [Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hCast : ((capCoefficient P G L j * x^(j+2) : ℝ) : ℂ) =
        (wpVolume G 0 (j+3) (fun i => if i.val=j+2 then L else 0) : ℂ) *
          (x : ℂ)^(j+2)/((2*(Real.pi : ℂ)^2)^j*((j+2).factorial : ℂ)) := by
      unfold capCoefficient capLengths
      push_cast
      ring
    rw [← hCast, Complex.ofReal_re]
    rfl
  have hNorm : |(planarCapSeries P G L x).re - S.re| ≤ ‖S - planarCapSeries P G L x‖ := by
    rw [abs_sub_comm, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have hB := actual_boundary_factor_upper (WP.densityY lam) L hY hL.1
  have hA : |a L| ≤ C := by
    change |c * L * WP.boundaryFactor (WP.densityY lam) L| ≤ C
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hc hL.1) hB.1)]
    have hExp : WP.boundaryFactor (WP.densityY lam) L ≤ Real.exp (L0/2) :=
      hB.2.trans (Real.exp_le_exp.mpr (by linarith only [hL.2]))
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hL.2 hc) hExp hB.1
      (mul_nonneg hc hL0)).trans (le_add_of_nonneg_left zero_le_one)
  rw [hDensity, hPrefix, ← mul_sub, abs_mul]
  calc
    _ ≤ C * (ε / C) := mul_le_mul hA (hNorm.trans hS) (abs_nonneg _) hC.le
    _ = ε := by field_simp [hC.ne']

/-- In the original positive-density sequence, the all-cusp W.10 density
minus its first K fixed cap types is the actual large-cap density, and it
is uniformly small on the entire fixed length box. -/
theorem actual_large_cap_waist_density_uniform
    (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (L0 : ℝ) (hL0 : 0 ≤ L0) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ m in atTop, ∀ L ∈ Icc 0 L0,
      |finiteLargeCapWaistDensity P (gs m) (ns m) K L| ≤ ε := by
  obtain ⟨K, hK⟩ := limiting_cap_prefix_uniform P G lam hlam L0 hL0 (ε / 2) (by positivity)
  let F (m : ℕ) := finiteLeadingWaistDensity P (gs m) (ns m)
  let f := limitLeadingWaistDensity P G lam
  let U (j m : ℕ) := prelimitCapWaistDensity P (gs m) (ns m) (j+2)
  let V (j : ℕ) := localCapWaistDensity P G lam j
  have hU (j : ℕ) : TendstoUniformlyOn (U j) (V j) atTop (Icc 0 L0) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    filter_upwards [actual_fixed_cap_waist_density_uniform P G gs ns hs hg lam hlam hd j L0 hL0
      (δ / 2) (by positivity)] with m hm
    intro L hL
    rw [Real.dist_eq, abs_sub_comm]
    exact (hm L hL).trans (by linarith)
  have hSum (k : ℕ) :
      TendstoUniformlyOn (fun m L => ∑ j ∈ Finset.range k, U j m L)
        (fun L => ∑ j ∈ Finset.range k, V j L) atTop (Icc 0 L0) := by
    induction k with
    | zero =>
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro δ hδ
      exact Eventually.of_forall (fun _ _ _ => by simpa only [Finset.range_zero, Finset.sum_empty,
        dist_self] using hδ)
    | succ k ih =>
      have h := ih.add (hU k)
      change TendstoUniformlyOn (fun m L => (∑ j ∈ Finset.range k, U j m L) + U k m L)
        (fun L => (∑ j ∈ Finset.range k, V j L) + V k L) atTop (Icc 0 L0) at h
      simpa only [Finset.sum_range_succ] using h
  have hW := (actual_leading_waist_density_w10.{u,v,0,0} P G gs ns hs hg lam hlam hd L0 hL0).2.1
  have hx : TendstoUniformlyOn (fun m L => F m L - ∑ j ∈ Finset.range K, U j m L)
      (fun L => f L - ∑ j ∈ Finset.range K, V j L) atTop (Icc 0 L0) :=
    hW.sub (hSum K)
  refine ⟨K, ?_⟩
  have hCusps := cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  filter_upwards [hCusps.eventually_ge_atTop (K+1),
    Metric.tendstoUniformlyOn_iff.mp hx (ε / 2) (by positivity)] with m hm hX
  intro L hL
  have hDiag := hX L hL
  have hEq : F m L - ∑ j ∈ Finset.range K, U j m L =
      finiteLargeCapWaistDensity P (gs m) (ns m) K L := by
    dsimp only [F, U]
    rw [finiteLeadingWaistDensity_eq_small_add_large P (gs m) (ns m) K hm L, add_sub_cancel_left]
  rw [Real.dist_eq, abs_sub_comm, hEq] at hDiag
  calc
    _ ≤ |finiteLargeCapWaistDensity P (gs m) (ns m) K L -
        (f L - ∑ j ∈ Finset.range K, V j L)| + |f L - ∑ j ∈ Finset.range K, V j L| :=
      by
        simpa only [sub_zero] using
          (abs_sub_le (finiteLargeCapWaistDensity P (gs m) (ns m) K L)
            (f L - ∑ j ∈ Finset.range K, V j L) 0)
    _ ≤ ε := by linarith only [hDiag, hK K le_rfl L hL]

private theorem finiteLargeCapWaistDensity_eq_sum (P : WP.PsiTheory)
    (g n K : ℕ) (L : ℝ) :
    finiteLargeCapWaistDensity P g n K L =
      ∑ j ∈ Finset.range (n-K-1), prelimitCapWaistDensity P g n (j+K+2) L := by
  symm
  unfold finiteLargeCapWaistDensity
  refine Finset.sum_bij (fun j _ => j+K+2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · intro j _ l _ he
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact ⟨k-(K+2), Finset.mem_range.mpr (by omega), by omega⟩

universe w z

/-- Actual physical WP expectation of the large cusp-count subcatalogue.
This identity applies on any finite length box, including lengths above
the short-collar threshold. -/
theorem actual_large_cap_waist_mean (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T) (g n K : ℕ) (hg : 2 ≤ g) (L : ℝ) (hL : 0 ≤ L) :
    (∫ X : G.Moduli g n (fun _ => 0), (generalPlanarTypeTailCount H X K L : ℝ)
        ∂wpProbability G g n) / physicalArea g n =
      ∫ t in 0..L, finiteLargeCapWaistDensity P g n K t := by
  classical
  simp only [generalPlanarTypeTailCount, Nat.cast_sum]
  rw [integral_finsetSum _ (fun j _ => WP.V5.Stage1.SinglePlanar.single_planar_integrable
    G (n := n) T MI hg (j+K+2) L), Finset.sum_div]
  have hCount (j : ℕ) :=
    actual_fixed_cap_waist_count_mean P G H T MI g n (j+K+2) hg (by omega) L hL
  simp_rw [hCount, finiteLargeCapWaistDensity_eq_sum]
  symm
  apply intervalIntegral.integral_finsetSum
  intro j _
  unfold prelimitCapWaistDensity oneBoundaryEnd
  apply Continuous.intervalIntegrable
  unfold boundaryVolumeModel
  fun_prop

/-- The actual number of large-cusp waists per unit area has arbitrarily
small eventual expectation on each original fixed length box. -/
theorem actual_large_cap_waist_mean_eventually_small
    (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ m in atTop,
      (∫ X : G.Moduli (gs m) (ns m) (fun _ => 0),
        (generalPlanarTypeTailCount H X K L : ℝ) ∂wpProbability G (gs m) (ns m)) /
          physicalArea (gs m) (ns m) ≤ ε := by
  have hLp : 0 < L + 1 := by linarith
  obtain ⟨K, hK⟩ := actual_large_cap_waist_density_uniform P G gs ns hs hg lam hlam hd L hL
    (ε / (L+1)) (div_pos hε hLp)
  refine ⟨K, ?_⟩
  filter_upwards [hg.eventually_ge_atTop 2, hK] with m hm hKm
  rw [actual_large_cap_waist_mean P G H T MI (gs m) (ns m) K hm L hL]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L)
    (C := ε / (L+1)) (f := finiteLargeCapWaistDensity P (gs m) (ns m) K) (by
      intro x hx
      rw [uIoc_of_le hL] at hx
      simpa only [Real.norm_eq_abs] using hKm x ⟨hx.1.le, hx.2⟩)
  calc
    _ ≤ |∫ t in 0..L, finiteLargeCapWaistDensity P (gs m) (ns m) K t| := le_abs_self _
    _ ≤ (ε / (L+1)) * L := by simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hL] using hb
    _ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hLp]
      nlinarith only [hε]

end WP.V5.Local.ConformalWitness.BadCapMultiplicity
