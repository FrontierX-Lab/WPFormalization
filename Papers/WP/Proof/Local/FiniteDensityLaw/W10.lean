import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.Uniform.Planar
import Papers.WP.Proof.Local.ActualFiniteDensityMean.Rescale
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The revised leading separating-waist density and the original quadratic
short-length bound, using the exact physical WP counting integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped Topology

namespace WP.V5.Local.FiniteDensityLaw
open WP.External WP.RandomGeometry WP.V5.Stage1.PositivePlanar WP.V5.Local.ParabolicMean WP.V5.FiniteMean
open WP.V5.Stage1.PositivePlanar.Weighted

/-- Exact Jacobian times the actual finite source's separating planar density,
normalized by the original physical area. -/
def finiteLeadingWaistDensity (P : WP.PsiTheory) (g n : ℕ) (L : ℝ) : ℝ :=
  L * (planarCutDensity P g n L / physicalArea g n)

/-- The paper's limiting density in (W.10), with the original full planar
cap series and the original limiting physical area per genus. -/
def limitLeadingWaistDensity (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam L : ℝ) : ℝ :=
  L * (positivePlanarDensity P G lam L / (2 * Real.pi * (2 + lam)))

private theorem continuous_planarCutDensity (P : WP.PsiTheory) (g n : ℕ) :
    Continuous (planarCutDensity P g n) := by
  unfold planarCutDensity
  apply continuous_finsetSum
  intro k _
  split_ifs
  · unfold oneBoundaryEnd boundaryVolumeModel
    fun_prop
  · exact continuous_const

private theorem rescaled_planar_density_uniform (P : WP.PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (gs ns : ℕ → ℕ)
    (hs : ∀ k, WP.Stable (gs k) (ns k)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam) (hd : Tendsto (fun k => (ns k : ℝ) / (gs k : ℝ)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun k L => planarCutDensity P (gs k) (ns k) L / physicalArea (gs k) (ns k))
      (fun L => positivePlanarDensity P G lam L / (2 * Real.pi * (2 + lam))) atTop (Icc 0 R) := by
  let F (k : ℕ) (L : ℝ) := planarCutDensity P (gs k) (ns k) L / (gs k : ℝ)
  let lim := positivePlanarDensity P G lam
  have hU : TendstoUniformlyOn F lim atTop (Icc 0 R) := planar_density_uniform P G gs ns hg lam hlam hd R hR
  have hC : ContinuousOn lim (Icc 0 R) := hU.continuousOn <| Frequently.of_forall fun k =>
    ((continuous_planarCutDensity P (gs k) (ns k)).div_const (gs k : ℝ)).continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hC
  have hb (L : ℝ) (hL : L ∈ Icc 0 R) : |lim L| ≤ max 0 B := by
    have h := (hB L hL).trans (le_max_right (0 : ℝ) B)
    simpa only [Real.norm_eq_abs] using h
  have hApprox (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ k ≥ N, ∀ L : ℝ, L ∈ Icc 0 R → |F k L - lim L| ≤ ε := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hU ε hε)
    refine ⟨N, fun k hk L hL => ?_⟩
    simpa only [Real.dist_eq, abs_sub_comm] using (hN k hk L hL).le
  have hScale := genus_area_scale_tendsto gs ns hs hg lam hlam hd
  have hNorm := uniform_scalar_rescale (fun L => L ∈ Icc 0 R) F lim hApprox
    (max 0 B) (le_max_left _ _) hb (fun k => (gs k : ℝ) / physicalArea (gs k) (ns k))
    (1 / (2 * Real.pi * (2 + lam))) hScale
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := hNorm (ε / 2) (by positivity)
  filter_upwards [hg.eventually_ge_atTop 1, eventually_ge_atTop N] with k hk₀ hk
  intro L hL
  have hg₀ : (gs k : ℝ) ≠ 0 := by exact_mod_cast (show gs k ≠ 0 by omega)
  have he : (gs k : ℝ) / physicalArea (gs k) (ns k) * F k L =
      planarCutDensity P (gs k) (ns k) L / physicalArea (gs k) (ns k) := by
    dsimp only [F]
    rw [div_mul_div_comm, mul_comm (gs k : ℝ), mul_div_mul_right _ _ hg₀]
  have ht := hN k hk L hL
  rw [he, show 1 / (2 * Real.pi * (2 + lam)) * lim L = lim L / (2 * Real.pi * (2 + lam)) by ring] at ht
  simpa only [Real.dist_eq, abs_sub_comm, lim] using ht.trans_lt (by linarith : ε / 2 < ε)

private theorem uniform_bound_of_continuous_limit {R : ℝ} (F : ℕ → ℝ → ℝ) (L : ℝ → ℝ)
    (hF : ∀ k, ContinuousOn (F k) (Icc 0 R)) (hL : ContinuousOn L (Icc 0 R))
    (hT : TendstoUniformlyOn F L atTop (Icc 0 R)) :
    ∃ B : ℝ, 0 < B ∧ (∀ x ∈ Icc 0 R, |L x| ≤ B) ∧
      ∀ k x, x ∈ Icc 0 R → |F k x| ≤ B := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hT 1 zero_lt_one)
  have hPrefix (n : ℕ) : ∃ B : ℝ, ∀ k < n, ∀ x ∈ Icc 0 R, |F k x| ≤ B := by
    induction n with
    | zero => exact ⟨0, fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
    | succ n ih =>
      obtain ⟨B,hB⟩ := ih
      obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF n)
      refine ⟨max B C, fun k hk x hx => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact (hB k hk x hx).trans (le_max_left _ _)
      · exact (by simpa only [Real.norm_eq_abs] using hC x hx : |F k x| ≤ C).trans (le_max_right _ _)
  obtain ⟨B₁,hB₁⟩ := hPrefix N
  let B := max 1 (max (B₀ + 1) B₁)
  have hBL : B₀ + 1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨B, zero_lt_one.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro x hx
    have hb : |L x| ≤ B₀ := by simpa only [Real.norm_eq_abs] using hB₀ x hx
    linarith
  · intro k x hx
    by_cases hk : k < N
    · exact (hB₁ k hk x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have he : |F k x - L x| < 1 := by
        simpa only [Real.dist_eq, abs_sub_comm] using hN k (Nat.le_of_not_gt hk) x hx
      have hl : |L x| ≤ B₀ := by simpa only [Real.norm_eq_abs] using hB₀ x hx
      calc
        |F k x| = |(F k x - L x) + L x| := by rw [sub_add_cancel]
        _ ≤ |F k x - L x| + |L x| := abs_add_le _ _
        _ ≤ B := by linarith

private theorem short_waist_bound {R d B : ℝ} (D : ℝ → ℝ)
    (hd : 0 ≤ d) (hR : d ≤ R) (hD : ContinuousOn D (Icc 0 R))
    (hB : ∀ t ∈ Icc 0 R, |D t| ≤ B) :
    (∫ t in Icc 0 d, t * D t) ≤ B * d^2 / 2 := by
  have hsub : Icc 0 d ⊆ Icc 0 R := fun t ht => ⟨ht.1, ht.2.trans hR⟩
  have h₁ : IntegrableOn (fun t => t * D t) (Icc 0 d) volume :=
    (continuousOn_id.mul (hD.mono hsub)).integrableOn_Icc
  have h₂ : IntegrableOn (fun t : ℝ => B * t) (Icc 0 d) volume :=
    (continuousOn_const.mul continuousOn_id).integrableOn_Icc
  have he : ∀ᵐ t ∂(volume.restrict (Icc 0 d)), t * D t ≤ B * t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB t (hsub ht))) ht.1).trans_eq (mul_comm _ _)
  calc
    _ ≤ ∫ t in Icc 0 d, B * t := integral_mono_ae h₁ h₂ he
    _ = B * d^2 / 2 := by
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd, integral_id]
      ring

/-- The literal leading separating-waist contribution in (W.10): the finite
physical WP density, its uniform limit even on the full closed window, and
the exact quadratic tail with a supremum over the entire sequence. -/
theorem actual_leading_waist_density_w10 (P : WP.PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (gs ns : ℕ → ℕ)
    (hs : ∀ k, WP.Stable (gs k) (ns k)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun k => (ns k : ℝ) / (gs k : ℝ)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 ≤ R) :
    (∀ (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H),
      MirzakhaniIntegration G H T → ∀ k, 2 ≤ gs k → ∀ f : ℝ → ℝ, Measurable f →
        (∀ t ∈ Icc 0 R, |f t| ≤ 1) →
        (∫ X : G.Moduli (gs k) (ns k) (fun _ => 0), planarSum H X R f
          ∂wpProbability G (gs k) (ns k)) / physicalArea (gs k) (ns k) =
          ∫ t in Icc 0 R, f t * finiteLeadingWaistDensity P (gs k) (ns k) t) ∧
    TendstoUniformlyOn (fun k => finiteLeadingWaistDensity P (gs k) (ns k))
      (limitLeadingWaistDensity P G lam) atTop (Icc 0 R) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → d ≤ R →
      sSup (range (fun k => ∫ t in Icc 0 d, finiteLeadingWaistDensity P (gs k) (ns k) t)) +
        (∫ t in Icc 0 d, limitLeadingWaistDensity P G lam t) ≤ C*d^2 := by
  let F (k : ℕ) (L : ℝ) := planarCutDensity P (gs k) (ns k) L / physicalArea (gs k) (ns k)
  let D (L : ℝ) := positivePlanarDensity P G lam L / (2 * Real.pi * (2 + lam))
  have hU : TendstoUniformlyOn F D atTop (Icc 0 R) :=
    rescaled_planar_density_uniform P G gs ns hs hg lam hlam hd R hR
  have hF (k : ℕ) : ContinuousOn (F k) (Icc 0 R) :=
    ((continuous_planarCutDensity P (gs k) (ns k)).div_const _).continuousOn
  have hD := hU.continuousOn (Frequently.of_forall hF)
  obtain ⟨B,hB,hBD,hBF⟩ := uniform_bound_of_continuous_limit F D hF hD hU
  refine ⟨?_, ?_, B, hB, ?_⟩
  · intro H T MI k hk f hf hb
    rw [planarSum_signed_mean H T MI hk R f hf 1 hb, ← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by unfold finiteLeadingWaistDensity; ring
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    let M := max 1 R
    have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU (ε / M) (div_pos hε hM)] with k hk
    intro t ht
    have h := hk t ht
    rw [Real.dist_eq, abs_sub_comm] at h
    change dist (t * D t) (t * F k t) < ε
    rw [Real.dist_eq, abs_sub_comm, ← mul_sub, abs_mul, abs_of_nonneg ht.1]
    calc
      _ ≤ M * |F k t - D t| :=
        mul_le_mul_of_nonneg_right (ht.2.trans (le_max_right _ _)) (abs_nonneg _)
      _ < ε := by nlinarith only [(lt_div_iff₀ hM).mp h]
  · intro d hd hR
    have hSup : sSup (range (fun k => ∫ t in Icc 0 d, finiteLeadingWaistDensity P (gs k) (ns k) t)) ≤
        B * d^2 / 2 := by
      apply csSup_le (range_nonempty _)
      rintro _ ⟨k,rfl⟩
      exact short_waist_bound (F k) hd.le hR (hF k) (hBF k)
    have hTail := short_waist_bound D hd.le hR hD hBD
    change _ + (∫ t in Icc 0 d, t * D t) ≤ _
    linarith

end WP.V5.Local.FiniteDensityLaw
