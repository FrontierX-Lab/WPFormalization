import Papers.WP.Proof.Local.BrownianDiscPotential
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.PlanarGreenBarrier
import Batteries.Tactic.OpenPrivate

/-! Strict superharmonic barriers on a plane minus closed discrete points.
A logarithmic outer barrier leaves only finitely many punctures to treat.
Each of these contributes one factor to a bounded rational function. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff

namespace WP.V5.Local.ConformalWitness.AnchoredHull.PlaneReturns

open WP.V5.Geometry.ConformalNormal (euclideanLaplacian)
open WP.V5.Spectral.FilledCurvature (euclideanLaplacian_eq euclideanLaplacian_comp_analytic)
open private laplacian_square_real_part from Papers.WP.Proof.Local.BrownianDiscPotential

private def mob (a : ℂ) (r : ℝ) (z : ℂ) := (r : ℂ) / (z - a)

private def outer (a : ℂ) (r : ℝ) (z : ℂ) :=
  1 + Real.log (dist z a) - Real.log r - (mob a r z).re ^ 2

private theorem outer_bound {a z : ℂ} {r : ℝ} (hr : 0 < r) (hz : r ≤ dist z a) :
    Real.log (dist z a) - Real.log r ≤ outer a r z := by
  have hn : ‖mob a r z‖ ≤ 1 := by
    rw [mob, norm_div, ← dist_eq_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact (div_le_one (hr.trans_le hz)).mpr hz
  have hs := (sq_le_one_iff_abs_le_one _).mpr ((Complex.abs_re_le_norm _).trans hn)
  unfold outer
  linarith

private theorem outer_strict {a z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ≠ a) :
    ContDiffAt ℝ 2 (outer a r) z ∧ euclideanLaplacian (outer a r) z < 0 := by
  let v : ℂ → ℝ := fun w => w.re ^ 2
  have hv : ContDiff ℝ 2 v := Complex.reCLM.contDiff.pow 2
  have ha : AnalyticAt ℂ (mob a r) z :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hz)
  have hd : deriv (mob a r) z ≠ 0 := by
    have hh := (hasDerivAt_const z (r : ℂ)).div
      ((hasDerivAt_id' z).sub_const a) (sub_ne_zero.mpr hz)
    change deriv ((fun _ : ℂ => (r : ℂ)) / (fun w : ℂ => w - a)) z ≠ 0
    rw [hh.deriv]
    simp only [zero_mul, mul_one, zero_sub]
    exact div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne'))
      (pow_ne_zero _ (sub_ne_zero.mpr hz))
  have hm : ContDiffAt ℝ 2 (v ∘ mob a r) z :=
    hv.contDiffAt.comp z (ha.contDiffAt.restrict_scalars ℝ)
  let u := ((fun _ : ℂ => (1 : ℝ)) + (fun w => Real.log (dist w a))) -
    (fun _ => Real.log r)
  have hu : HarmonicAt u z := by
    have h : AnalyticAt ℂ (fun w : ℂ => w - a) z := analyticAt_id.sub analyticAt_const
    have h' : HarmonicAt (fun w => Real.log (dist w a)) z := by
      simpa only [dist_eq_norm] using h.harmonicAt_log_norm (sub_ne_zero.mpr hz)
    exact ((harmonicAt_const _).add h').sub (harmonicAt_const _)
  change ContDiffAt ℝ 2 (u - v ∘ mob a r) z ∧ euclideanLaplacian (u - v ∘ mob a r) z < 0
  refine ⟨hu.1.sub hm, ?_⟩
  rw [euclideanLaplacian_eq (u - v ∘ mob a r) z (hu.1.sub hm), hu.1.laplacian_sub hm,
    hu.2.eq_of_nhds,
    Pi.zero_apply, ← euclideanLaplacian_eq _ _ hm,
    euclideanLaplacian_comp_analytic v _ _ hv.contDiffAt ha]
  unfold v
  rw [laplacian_square_real_part]
  have hpos := norm_pos_iff.mpr hd
  exact sub_neg.mpr (by positivity)

private theorem inner_factors (P : Set ℂ) (hPc : IsClosed P) (hPd : IsDiscrete P)
    (a : ℂ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∃ p : ℂ → ℂ, (∀ z ≠ a, AnalyticAt ℂ p z) ∧
      (∀ z, r ≤ dist z a → ‖p z‖ ≤ 1) ∧
      (∀ z ∈ P, dist z a ≤ R → p z = 0) ∧ (∀ z ∉ P, z ≠ a → p z ≠ 0) := by
  classical
  let T := P ∩ closedBall a R
  have hT : T.Finite := ((isCompact_closedBall a R).inter_left hPc).finite
    (hPd.mono inter_subset_left)
  let E := hT.toFinset
  have hE (b : ℂ) : b ∈ E ↔ b ∈ P ∧ dist b a ≤ R := by
    rw [Set.Finite.mem_toFinset]
    rfl
  let c := 1 + R / r
  have hc : 0 < c := by unfold c; positivity
  let p := fun z : ℂ => ∏ b ∈ E, (z - b) / ((c : ℂ) * (z - a))
  have hden (z : ℂ) (hz : z ≠ a) : (c : ℂ) * (z - a) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') (sub_ne_zero.mpr hz)
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro z hz
    unfold p
    have := hden z hz
    fun_prop (disch := assumption)
  · intro z hz
    unfold p
    rw [norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro b hb
    have hb' := ((hE b).mp hb).2
    have hz' := hr.trans_le hz
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
      ← dist_eq_norm, ← dist_eq_norm, div_le_one (mul_pos hc hz')]
    have h := mul_le_mul_of_nonneg_left hz (div_nonneg hR.le hr.le)
    rw [div_mul_cancel₀ _ hr.ne'] at h
    unfold c
    linarith [dist_triangle_right z b a]
  · intro z hz hzR
    apply Finset.prod_eq_zero ((hE z).mpr ⟨hz,hzR⟩)
    simp
  · intro z hz hza
    apply Finset.prod_ne_zero_iff.mpr
    intro b hb
    exact div_ne_zero (sub_ne_zero.mpr (fun h => hz (h.symm ▸ ((hE b).mp hb).1))) (hden z hza)

private theorem scaled_small {J : Set ℂ} (hJ : IsCompact J)
    {f : ℂ → ℝ} (hf : ContinuousOn f J) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ J, c * f z ≤ ε := by
  obtain ⟨C,hC⟩ := hJ.exists_bound_of_continuousOn hf
  obtain ⟨c,hc,hle⟩ := exists_pos_mul_lt he C
  refine ⟨c,hc,fun z hz => ?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC z hz)) hc.le).trans hle.le

private theorem raw_strict {a z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ≠ a)
    {p : ℂ → ℂ} (hp : AnalyticAt ℂ p z) (hp0 : p z ≠ 0)
    {α : ℝ} (ha : 0 < α) (β : ℝ) :
    let f := α • outer a r - β • (fun w => Real.log ‖p w‖)
    ContDiffAt ℝ 2 f z ∧ euclideanLaplacian f z < 0 := by
  intro f
  obtain ⟨ho,hl⟩ := outer_strict hr hz
  have hh := (hp.harmonicAt_log_norm hp0).const_smul (c := β)
  have hc : ContDiffAt ℝ 2 (α • outer a r) z := contDiffAt_const.smul ho
  have hd : ContDiffAt ℝ 2 f z := hc.sub hh.1
  refine ⟨hd, ?_⟩
  rw [euclideanLaplacian_eq _ _ hd]
  unfold f
  rw [hc.laplacian_sub hh.1, hh.2.eq_of_nhds, Pi.zero_apply, sub_zero, laplacian_smul α ho,
    smul_eq_mul, ← euclideanLaplacian_eq _ _ ho]
  exact mul_neg_of_pos_of_neg ha hl

private theorem compact_comparison (P : Set ℂ) (a : ℂ) {r R : ℝ} (hr : 0 < r)
    {p : ℂ → ℂ} (hp : ∀ z ≠ a, AnalyticAt ℂ p z)
    (hz : ∀ z ∈ P, dist z a ≤ R → p z = 0) {t : ℝ} (ht : 0 < t) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ Pᶜ ∧
      ∀ z, r ≤ dist z a → dist z a ≤ R → t ≤ ‖p z‖ → z ∈ K := by
  let D : Set ℂ := closedBall a R ∩ (ball a r)ᶜ
  have hc : IsCompact D := (isCompact_closedBall a R).inter_right isOpen_ball.isClosed_compl
  have hcont : ContinuousOn p D := by
    intro z h
    exact (hp z (fun he => h.2 (he.symm ▸ mem_ball_self hr))).continuousAt.continuousWithinAt
  refine ⟨D ∩ (fun z => ‖p z‖) ⁻¹' Ici t, 
    hc.of_isClosed_subset (hcont.norm.preimage_isClosed_of_isClosed hc.isClosed isClosed_Ici)
      inter_subset_left, ?_, ?_⟩
  · intro z h hbad
    have hh : t ≤ ‖p z‖ := h.2
    rw [hz z hbad h.1.1, norm_zero] at hh
    exact ht.not_ge hh
  · intro z h1 h2 h3
    exact ⟨⟨h2, not_lt.mpr h1⟩, h3⟩

/-- On the complement of the given disk the potential is strictly
superharmonic. Its sublevel set there is trapped in a compact subset of
the original punctured plane, including when infinitely many points
have been deleted. -/
theorem plane_barrier (P : Set ℂ) (hPc : IsClosed P) (hPd : IsDiscrete P)
    (a : ℂ) {r : ℝ} (hr : 0 < r) {J : Set ℂ} (hJ : IsCompact J)
    (hJ' : ∀ z ∈ J, z ∉ P ∧ 2 * r < dist z a) {ε : ℝ} (he : 0 < ε) :
    ∃ (F : ℂ → ℝ) (K : Set ℂ), IsCompact K ∧ K ⊆ Pᶜ ∧
      (∀ z ∉ P, ContDiffAt ℝ 2 F z) ∧ (∀ z ∉ P, 0 ≤ F z) ∧
      (∀ z ∉ P, 2 * r < dist z a → euclideanLaplacian F z < 0) ∧
      (∀ z ∉ P, 2 * r < dist z a → F z < 1 → z ∈ K) ∧
      (∀ z ∈ J, F z ≤ ε) := by
  have h2 : r < 2 * r := by linarith
  have hjz (z : ℂ) (hz : z ∈ J) : z ≠ a :=
    dist_pos.mp ((hr.trans h2).trans (hJ' z hz).2)
  have ho : ContinuousOn (outer a r) J := fun z hz =>
    (outer_strict hr (hjz z hz)).1.continuousAt.continuousWithinAt
  obtain ⟨α,ha,haJ⟩ := scaled_small hJ ho (half_pos he)
  let R := Real.exp (1 / α + Real.log r)
  obtain ⟨p,hp,hp1,hpz,hpn⟩ := inner_factors P hPc hPd a hr (Real.exp_pos (1 / α + Real.log r))
  have hlog : ContinuousOn (fun z => -Real.log ‖p z‖) J := fun z hz =>
    (((hp z (hjz z hz)).harmonicAt_log_norm
      (hpn z (hJ' z hz).1 (hjz z hz))).1.continuousAt.neg).continuousWithinAt
  obtain ⟨β,hb,hbJ⟩ := scaled_small hJ hlog (half_pos he)
  let t := Real.exp (-(1 / β))
  obtain ⟨K,hK,hKP,hk⟩ := compact_comparison P a hr hp hpz (Real.exp_pos (-(1 / β)))
  let f := α • outer a r - β • (fun z => Real.log ‖p z‖)
  let b : ContDiffBump a := ⟨r,2*r,hr,h2⟩
  let F := fun z => (1 - b z) * f z
  have hF (z : ℂ) (hz : 2 * r < dist z a) : F =ᶠ[𝓝 z] f := by
    have hnear : ∀ᶠ w in 𝓝 z, 2*r < dist w a :=
      (continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds hz)
    filter_upwards [hnear] with w hw
    simp [F, b.zero_of_le_dist (x := w) hw.le]
  have hfn (z : ℂ) (hz : r ≤ dist z a) :
      0 ≤ α * outer a r z ∧ β * Real.log ‖p z‖ ≤ 0 := by
    have h0 := (Real.log_le_log hr hz)
    exact ⟨mul_nonneg ha.le ((sub_nonneg.mpr h0).trans (outer_bound hr hz)),
      mul_nonpos_of_nonneg_of_nonpos hb.le (Real.log_nonpos (norm_nonneg _) (hp1 z hz))⟩
  have hft (z : ℂ) (hz : z ∉ P) (hza : z ≠ a) :
      ContDiffAt ℝ 2 f z ∧ euclideanLaplacian f z < 0 :=
    raw_strict hr hza (hp z hza) (hpn z hz hza) ha β
  refine ⟨F,K,hK,hKP,?_,?_,?_,?_,?_⟩
  · intro z hz
    by_cases hza : z = a
    · subst z
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds a hr] with w hw
      have hw' : w ∈ closedBall a b.rIn := (mem_ball.mp hw).le
      simp [F, b.one_of_mem_closedBall hw']
    · have hbc : ContDiff ℝ 2 (b : ℂ → ℝ) := b.contDiff (n := 2)
      exact (contDiffAt_const.sub hbc.contDiffAt).mul (hft z hz hza).1
  · intro z _
    by_cases h : r ≤ dist z a
    · exact mul_nonneg (sub_nonneg.mpr b.le_one) (sub_nonneg.mpr
        ((hfn z h).2.trans (hfn z h).1))
    · have hw : z ∈ closedBall a b.rIn := (lt_of_not_ge h).le
      simp [F, b.one_of_mem_closedBall hw]
  · intro z hz hrz
    rw [brownian_laplacian_germ _ _ _ (hF z hrz)]
    exact (hft z hz (dist_pos.mp ((hr.trans h2).trans hrz))).2
  · intro z hz hrz hsmall
    have hr' := (h2.trans hrz).le
    rw [(hF z hrz).eq_of_nhds] at hsmall
    change α * outer a r z - β * Real.log ‖p z‖ < 1 at hsmall
    obtain ⟨h1,h2'⟩ := hfn z hr'
    refine hk z hr' ?_ ?_
    · apply (Real.log_le_iff_le_exp (hr.trans_le hr')).mp
      have h := (lt_div_iff₀' ha).mpr (show α * outer a r z < 1 from by linarith)
      linarith [outer_bound hr hr']
    · apply (Real.le_log_iff_exp_le (norm_pos_iff.mpr
        (hpn z hz (dist_pos.mp (hr.trans_le hr'))))).mp
      rw [neg_le, le_div_iff₀' hb]
      linarith
  · intro z hz
    rw [(hF z (hJ' z hz).2).eq_of_nhds]
    change α * outer a r z - β * Real.log ‖p z‖ ≤ ε
    linarith [haJ z hz, hbJ z hz]

end WP.V5.Local.ConformalWitness.AnchoredHull.PlaneReturns
