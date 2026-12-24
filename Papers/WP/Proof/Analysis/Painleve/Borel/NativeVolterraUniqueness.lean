import Papers.WP.Proof.Analysis.Painleve.Borel.VolterraAnalyticFixedPoint

/-! Genuine local uniqueness for analytic solutions of the native Borel
Volterra equation. The proof restricts actual solutions to a small compact
ball and uses the proved Lipschitz estimate for the actual weighted operator. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter Metric MeasureTheory
open scoped Topology

@[simp] lemma nativeVolterraRhs_zero (f : ℂ → ℂ) : nativeVolterraRhs f 0 = 0 := by
  simp [nativeVolterraRhs, segmentConvolution]

lemma nativeVolterraRhs_congrOn {K : Set ℂ} (hK : Convex ℝ K) (h0 : (0 : ℂ) ∈ K)
    {f g : ℂ → ℂ} (hfg : EqOn f g K) {p : ℂ} (hp : p ∈ K) :
    nativeVolterraRhs f p = nativeVolterraRhs g p := by
  have hlin : (∫ t : ℝ in 0..1, (t : ℂ) * f ((t : ℂ) * p)) =
      ∫ t : ℝ in 0..1, (t : ℂ) * g ((t : ℂ) * p) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
    dsimp only
    rw [hfg (complex_real_fraction_mem hK h0 hp ht')]
  have hquad : segmentConvolution f f p = segmentConvolution g g p := by
    unfold segmentConvolution
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht
    have hrev : (1 - (t : ℂ)) * p ∈ K := by
      have h : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht'.2, by linarith [ht'.1]⟩
      simpa only [Complex.ofReal_sub, Complex.ofReal_one] using complex_real_fraction_mem hK h0 hp h
    dsimp only
    rw [hfg (complex_real_fraction_mem hK h0 hp ht'), hfg hrev]
  simp only [nativeVolterraRhs, hlin, hquad]

section Compact
variable {K : Set ℂ} [CompactSpace K]

omit [CompactSpace K] in
lemma exponentialLift_one_neg_one (u : C(K, ℂ)) :
    exponentialLift 1 (exponentialLift (-1) u) = u := by
  ext p
  change (Real.exp (1 * ‖(p : ℂ)‖) : ℂ) *
    ((Real.exp (-1 * ‖(p : ℂ)‖) : ℂ) * u p) = u p
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  norm_num

lemma exponentialLift_neg_one_norm_le (u : C(K, ℂ)) : ‖exponentialLift (-1) u‖ ≤ ‖u‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro p
  change ‖(Real.exp (-1 * ‖(p : ℂ)‖) : ℂ) * u p‖ ≤ ‖u‖
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]
  have he : Real.exp (-1 * ‖(p : ℂ)‖) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg (p : ℂ)])
  exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans (by simpa using u.norm_coe_le_norm p)

omit [CompactSpace K] in
lemma exponentialLift_one_injective : Function.Injective (exponentialLift (K := K) 1) := by
  intro u v h
  ext p
  have he := congrArg (fun w : C(K, ℂ) => w p) h
  change (Real.exp (1 * ‖(p : ℂ)‖) : ℂ) * u p =
    (Real.exp (1 * ‖(p : ℂ)‖) : ℂ) * v p at he
  exact mul_left_cancel₀ (by exact_mod_cast Real.exp_ne_zero (1 * ‖(p : ℂ)‖)) he

/-- Uniqueness of genuine continuous fixed points with norm at most one on a
small compact convex domain. The denominator and radius bounds are explicit. -/
lemma nativeVolterra_continuous_fixedPoints_eq (hK : Convex ℝ K) (h0 : (0 : ℂ) ∈ K)
    (hden : ∀ p : K, (p : ℂ) ^ 2 - 1 ≠ 0)
    (hMb : ∀ p : K, ‖((p : ℂ) ^ 2 - 1)⁻¹‖ ≤ 2)
    (hRb : ∀ p : K, ‖(p : ℂ)‖ ≤ 1 / 8)
    (f g : C(K, ℂ)) (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (hfe : ∀ p : K, f p = nativeVolterraRhs (extendValue f) p)
    (hge : ∀ p : K, g p = nativeVolterraRhs (extendValue g) p) : f = g := by
  let u := exponentialLift (-1) f
  let v := exponentialLift (-1) g
  let T := weightedVolterraOperator hK h0 hden 1
  have hu : ‖u‖ ≤ 1 := (exponentialLift_neg_one_norm_le f).trans hf
  have hv : ‖v‖ ≤ 1 := (exponentialLift_neg_one_norm_le g).trans hg
  have hfixed (w : C(K, ℂ)) (hw : ∀ p : K, w p = nativeVolterraRhs (extendValue w) p) :
      T (exponentialLift (-1) w) = exponentialLift (-1) w := by
    apply exponentialLift_one_injective
    rw [exponentialLift_one_neg_one]
    ext p
    rw [exponentialLift_operator_eq, exponentialLift_one_neg_one, ← hw p]
  have hTu : T u = u := hfixed f hfe
  have hTv : T v = v := hfixed g hge
  have hcon := weightedVolterra_half_lipschitz hK h0 hden 2 (1 / 8) 1 1
    (by norm_num) (by norm_num) (by norm_num) hMb hRb (by norm_num) (by norm_num) u v hu hv
  change ‖T u - T v‖ ≤ (1 / 2) * ‖u - v‖ at hcon
  rw [hTu, hTv] at hcon
  have huv : u = v := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u - v)]))
  have he := congrArg (exponentialLift 1) huv
  simpa only [u, v, exponentialLift_one_neg_one] using he

end Compact

/-- Genuine local uniqueness for analytic germs satisfying the actual native
Volterra equation near zero. Analyticity is used to obtain continuous functions
on a common closed ball, not as an assumption of solution uniqueness. -/
theorem nativeVolterra_solution_eventuallyEq {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hfe : ∀ᶠ z in 𝓝 0, f z = nativeVolterraRhs f z)
    (hge : ∀ᶠ z in 𝓝 0, g z = nativeVolterraRhs g z) : f =ᶠ[𝓝 0] g := by
  have hf0 : f 0 = 0 := by simpa using hfe.self_of_nhds
  have hg0 : g 0 = 0 := by simpa using hge.self_of_nhds
  have hfb : ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z‖ < 1 :=
    hf.continuousAt.norm.tendsto.eventually (gt_mem_nhds (by simp [hf0]))
  have hgb : ∀ᶠ z in 𝓝 (0 : ℂ), ‖g z‖ < 1 :=
    hg.continuousAt.norm.tendsto.eventually (gt_mem_nhds (by simp [hg0]))
  have hall : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z ∧
      f z = nativeVolterraRhs f z ∧ g z = nativeVolterraRhs g z ∧ ‖f z‖ < 1 ∧ ‖g z‖ < 1 := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt, hfe, hge, hfb, hgb]
      with z hfa hga hfs hgs hfn hgn
    exact ⟨hfa, hga, hfs, hgs, hfn, hgn⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hall
  let δ : ℝ := min (ε / 2) (1 / 8)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  let K : Set ℂ := closedBall 0 δ
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) δ)
  have hK : Convex ℝ K := convex_closedBall 0 δ
  have h0 : (0 : ℂ) ∈ K := mem_closedBall_self hδ.le
  have hsub : K ⊆ ball 0 ε := closedBall_subset_ball hδε
  have ha (z : ℂ) (hz : z ∈ K) : AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z ∧
      f z = nativeVolterraRhs f z ∧ g z = nativeVolterraRhs g z ∧ ‖f z‖ < 1 ∧ ‖g z‖ < 1 :=
    hεsub (hsub hz)
  have hfc : ContinuousOn f K := fun z hz => (ha z hz).1.continuousAt.continuousWithinAt
  have hgc : ContinuousOn g K := fun z hz => (ha z hz).2.1.continuousAt.continuousWithinAt
  let fC : C(K, ℂ) := ⟨fun p => f p, continuousOn_iff_continuous_domRestrict.mp hfc⟩
  let gC : C(K, ℂ) := ⟨fun p => g p, continuousOn_iff_continuous_domRestrict.mp hgc⟩
  have hfn : ‖fC‖ ≤ 1 := (ContinuousMap.norm_le _ (by norm_num)).mpr
    (fun p => (ha p p.property).2.2.2.2.1.le)
  have hgn : ‖gC‖ ≤ 1 := (ContinuousMap.norm_le _ (by norm_num)).mpr
    (fun p => (ha p p.property).2.2.2.2.2.le)
  have hRb (p : K) : ‖(p : ℂ)‖ ≤ 1 / 8 := by
    have hp : ‖(p : ℂ)‖ ≤ δ := by simpa only [K, mem_closedBall, dist_zero_right] using p.property
    exact hp.trans (min_le_right _ _)
  have hdenlower (p : K) : 1 / 2 ≤ ‖(p : ℂ) ^ 2 - 1‖ := by
    have hs : ‖(p : ℂ) ^ 2‖ ≤ 1 / 64 := by
      rw [norm_pow]
      nlinarith [hRb p, norm_nonneg (p : ℂ)]
    have hr := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ 2)
    rw [norm_one, norm_sub_rev] at hr
    linarith
  have hden (p : K) : (p : ℂ) ^ 2 - 1 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hdenlower p))
  have hMb (p : K) : ‖((p : ℂ) ^ 2 - 1)⁻¹‖ ≤ 2 := by
    rw [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (hden p))]
    linarith [hdenlower p]
  have hcf : EqOn (extendValue fC) f K := by
    intro z hz
    exact extendValue_coe fC ⟨z, hz⟩
  have hcg : EqOn (extendValue gC) g K := by
    intro z hz
    exact extendValue_coe gC ⟨z, hz⟩
  have hfeC (p : K) : fC p = nativeVolterraRhs (extendValue fC) p :=
    (ha p p.property).2.2.1.trans (nativeVolterraRhs_congrOn hK h0 hcf p.property).symm
  have hgeC (p : K) : gC p = nativeVolterraRhs (extendValue gC) p :=
    (ha p p.property).2.2.2.1.trans (nativeVolterraRhs_congrOn hK h0 hcg p.property).symm
  have he : fC = gC := nativeVolterra_continuous_fixedPoints_eq hK h0 hden hMb hRb
    fC gC hfn hgn hfeC hgeC
  filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with z hz
  exact congrArg (fun w : C(K, ℂ) => w ⟨z, ball_subset_closedBall hz⟩) he

end WP.Analysis.PainleveBorel
