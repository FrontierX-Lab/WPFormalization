import Papers.WP.Proof.Analysis.PositiveProductCoefficients
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
/-! Reciprocal-power sums for a normally convergent positive-root resolvent.
This is ordinary analytic coefficient extraction, with all convergence bounds
proved from summability of reciprocal roots. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsInitialHProof
open WP.Analysis Set MeasureTheory Filter
open scoped Topology

lemma coeff_tendsto_uniform_disk {ι:Type*} {l:Filter ι} [l.NeBot]
    (F:ι→ℂ→ℂ) (f:ℂ→ℂ) (δ:ℝ) (hδ:0<δ)
    (hF:∀i,DifferentiableOn ℂ (F i) (Metric.closedBall 0 δ))
    (hf:DifferentiableOn ℂ f (Metric.closedBall 0 δ))
    (hu:TendstoUniformlyOn F f l (Metric.closedBall 0 δ)) (n:ℕ) :
    Tendsto (fun i => WP.coeff (F i) n) l (𝓝 (WP.coeff f n)) := by
  have hmem : (0:ℂ)∈interior (Metric.closedBall 0 δ) := by
    rw [interior_closedBall _ (ne_of_gt hδ)]
    simp [hδ]
  have hfA := hf.analyticAt (mem_interior_iff_mem_nhds.mp hmem)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0<(ε/2)*δ^n := by positivity
  have hU := Metric.tendstoUniformlyOn_iff.mp hu ((ε/2)*δ^n) he
  filter_upwards [hU] with i hi
  have hFA := (hF i).analyticAt (mem_interior_iff_mem_nhds.mp hmem)
  have hSub : WP.coeff (fun z => F i z-f z) n=WP.coeff (F i) n-WP.coeff f n := by
    have he := congrArg (PowerSeries.coeff n) (taylor_sub hFA hfA)
    simpa only [taylor_coeff,map_sub] using he
  have hc : ∀z∈Metric.sphere (0:ℂ) δ,‖F i z-f z‖≤(ε/2)*δ^n := by
    intro z hz
    have hh := hi z (Metric.sphere_subset_closedBall hz)
    rw [dist_comm,dist_eq_norm] at hh
    exact hh.le
  have hb := coeff_norm_le_circle_bound (fun z => F i z-f z) δ ((ε/2)*δ^n)
    hδ ((hF i).sub hf) hc n
  rw [dist_eq_norm,← hSub]
  calc
    _≤((ε/2)*δ^n)/δ^n := hb
    _=ε/2 := by field_simp
    _<ε := by linarith

lemma resolvent_coefficient (r:ℝ) (hr:0<r) (n:ℕ) :
    WP.coeff (fun z:ℂ => ((r:ℂ)-z)⁻¹) n=((r⁻¹)^(n+1):ℝ) := by
  have he : (fun z:ℂ => ((r:ℂ)-z)⁻¹)=(fun z:ℂ => ((-1)*z+(r:ℂ))⁻¹) := by
    funext z;congr 1;ring
  have hrC : (r:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  unfold WP.coeff
  rw [he,iteratedDeriv_eq_iterate,iter_deriv_inv_linear]
  simp only [mul_zero,zero_add]
  have hs : (-1:ℂ)^n*(-1)^n=1 := by rw [← mul_pow];norm_num
  have hn : (n.factorial:ℂ)≠0 := by exact_mod_cast n.factorial_ne_zero
  rw [show (-1-(n:ℤ))= -((n+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast]
  push_cast
  rw [← inv_pow]
  calc
    _= ((-1:ℂ)^n*(-1)^n)*(n.factorial:ℂ)*(r:ℂ)⁻¹^(n+1)/(n.factorial:ℂ) := by ring
    _= (r:ℂ)⁻¹^(n+1) := by rw [hs];field_simp

lemma positive_resolvent_bound (r a:ℝ) (ha:0<a) (hr:a≤r) (z:ℂ) (hz:‖z‖≤a/2) :
    ‖((r:ℂ)-z)⁻¹‖≤2*r⁻¹ ∧ (r:ℂ)-z≠0 := by
  have hrp : 0<r := ha.trans_le hr
  have hl : r/2≤‖(r:ℂ)-z‖ := by
    have he := norm_sub_norm_le (r:ℂ) z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hrp] at he
    linarith
  have hden : 0<‖(r:ℂ)-z‖ := lt_of_lt_of_le (by positivity) hl
  constructor
  · rw [norm_inv]
    calc
      _≤(r/2)⁻¹ := inv_anti₀ (by positivity) hl
      _=2*r⁻¹ := by field_simp
  · exact norm_ne_zero_iff.mp (ne_of_gt hden)

lemma positive_resolvent_hasSum_coeff (ρ:ℕ→ℝ) (a:ℝ) (ha:0<a)
    (hρ:∀j,a≤ρ j) (hs:Summable (fun j => (ρ j)⁻¹)) (n:ℕ) :
    HasSum (fun j => ((ρ j)⁻¹^(n+1):ℂ))
      (WP.coeff (fun z:ℂ => ∑' j,((ρ j:ℂ)-z)⁻¹) n) := by
  let F : ℕ→ℂ→ℂ := fun j z => ((ρ j:ℂ)-z)⁻¹
  let S : ℂ→ℂ := fun z => ∑' j,F j z
  have hp (j:ℕ) : 0<ρ j := ha.trans_le (hρ j)
  have hb (j:ℕ) (z:ℂ) (hz:z∈Metric.closedBall 0 (a/2)) : ‖F j z‖≤2*(ρ j)⁻¹ :=
    (positive_resolvent_bound _ a ha (hρ j) z (by simpa using hz)).1
  have hFA (j:ℕ) (z:ℂ) (hz:‖z‖≤a/2) : AnalyticAt ℂ (F j) z :=
    (analyticAt_const.sub analyticAt_id).inv (positive_resolvent_bound _ a ha (hρ j) z hz).2
  have hSD : DifferentiableOn ℂ S (Metric.ball 0 (a/2)) := by
    apply Complex.differentiableOn_tsum_of_summable_norm (hs.mul_left 2)
      (fun j z hz => (hFA j z (by
        have hh : ‖z‖<a/2 := by simpa using hz
        exact hh.le)).differentiableAt.differentiableWithinAt)
      Metric.isOpen_ball
    intro j z hz
    exact hb j z (Metric.ball_subset_closedBall hz)
  have hSD' : DifferentiableOn ℂ S (Metric.closedBall 0 (a/4)) :=
    hSD.mono (by
      intro z hz
      rw [Metric.mem_ball,dist_zero_right]
      have hh : ‖z‖≤a/4 := by simpa using hz
      linarith)
  have hFD (s:Finset ℕ) : DifferentiableOn ℂ (fun z => ∑j∈s,F j z) (Metric.closedBall 0 (a/4)) := by
    apply DifferentiableOn.fun_sum
    intro j _ z hz
    apply (hFA j z ?_).differentiableAt.differentiableWithinAt
    have hh:‖z‖≤a/4 := by simpa using hz
    linarith
  have hU : TendstoUniformlyOn (fun s:Finset ℕ => fun z:ℂ => ∑j∈s,F j z) S atTop
      (Metric.closedBall 0 (a/4)) := by
    apply tendstoUniformlyOn_tsum (hs.mul_left 2)
    intro j z hz
    apply hb j z
    have hh:‖z‖≤a/4 := by simpa using hz
    simpa using (hh.trans (by linarith : a/4≤a/2))
  have ht := coeff_tendsto_uniform_disk _ S (a/4) (by positivity) hFD hSD' hU n
  have hc (s:Finset ℕ) : WP.coeff (fun z => ∑j∈s,F j z) n=∑j∈s,((ρ j)⁻¹^(n+1):ℂ) := by
    unfold WP.coeff
    rw [iteratedDeriv_fun_sum (fun j _ => (hFA j 0 (by simp;positivity)).contDiffAt),Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [WP.coeff,F,Complex.ofReal_pow,Complex.ofReal_inv] using resolvent_coefficient _ (hp j) n
  exact (show HasSum (fun j => ((ρ j)⁻¹^(n+1):ℂ)) (WP.coeff S n) from ht.congr hc)

end WP.V5.FoundationsInitialHProof
