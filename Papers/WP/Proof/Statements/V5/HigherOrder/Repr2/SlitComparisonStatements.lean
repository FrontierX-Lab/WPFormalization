import Mathlib
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenLimitHarmonic
import VersoBlueprint.Attribute
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Papers.WP.Proof.HigherOrder.V5SlitComparisonDefinitions
import Papers.WP.Proof.HigherOrder.V5SlitPropagationComplete
import Papers.WP.Proof.HigherOrder.V5SlitTwoConstantsProof

/-! A precise ordinary Dirichlet specification for slit harmonic measure and
the paper's finite Green comparison. The specification contains only the
classical PDE and boundary data, never a desired paper comparison inequality.
No globally chosen harmonic measure or existence proof is hidden in a definition. -/
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace WP.V5.Task2.HigherOrder.Repr2

namespace SlitApprox

open WP.HigherOrder.V5 Metric

/-- One quadratic step. It preserves the unit slit while enlarging the outer disk. -/
private def cover (a b : ℝ) (z : ℂ) : ℂ :=
  ((b : ℂ) * z ^ 2 - (a : ℂ) ^ 2) / ((a : ℂ) ^ 2 - ((b⁻¹ : ℝ) : ℂ) * z ^ 2)

private lemma unit_square (z : ℂ) :
    z ∈ realSlit 1 ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z ^ 2 = (t : ℂ) := by
  constructor
  · rintro ⟨hi,hr⟩
    refine ⟨z.re ^ 2, sq_nonneg _, ?_, ?_⟩
    · nlinarith [sq_abs z.re, abs_nonneg z.re]
    · apply Complex.ext <;> simp [pow_two,hi]
  · rintro ⟨t,ht,hu,he⟩
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im] at hr hi
    have hz : z.im = 0 := by
      have hh : z.re * z.im = 0 := by linarith
      rcases mul_eq_zero.mp hh with hr'|hi'
      · rw [hr'] at hr
        nlinarith [sq_nonneg z.im]
      · exact hi'
    exact ⟨hz,abs_le.mpr ⟨by nlinarith [hz], by nlinarith [hz]⟩⟩

private lemma cover_den {a b : ℝ} (ha : 1 < a) (hb : 1 < b) {z : ℂ} (hz : ‖z‖ ≤ a) :
    (a : ℂ) ^ 2 - ((b⁻¹ : ℝ) : ℂ) * z ^ 2 ≠ 0 := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have he : ‖((b⁻¹ : ℝ) : ℂ) * z ^ 2‖ < ‖(a : ℂ) ^ 2‖ := by
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb'), abs_of_pos ha']
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 2)
      (inv_nonneg.mpr hb'.le)).trans_lt (by
        simpa using mul_lt_mul_of_pos_right (inv_lt_one_of_one_lt₀ hb) (sq_pos_of_pos ha'))
  exact sub_ne_zero.mpr fun h => he.ne (congrArg norm h.symm)

private lemma cover_norm {a b : ℝ} (ha : 1 < a) (hb : 1 < b) {z : ℂ} (hz : ‖z‖ ≤ a) :
    ‖cover a b z‖ ≤ b ∧ (‖z‖ = a → ‖cover a b z‖ = b) := by
  let N := (b : ℂ) * z ^ 2 - (a : ℂ) ^ 2
  let D := (a : ℂ) ^ 2 - ((b⁻¹ : ℝ) : ℂ) * z ^ 2
  have hd : 0 < ‖D‖ := norm_pos_iff.mpr (cover_den ha hb hz)
  have hb' : 0 < b := by linarith
  have hD : (b : ℂ) * D = b * (a : ℂ) ^ 2 - z ^ 2 := by
    unfold D
    rw [mul_sub, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast hb'.ne'),
      one_mul]
  have h : (b * ‖D‖) ^ 2 - ‖N‖ ^ 2 = (b ^ 2 - 1) * ((a ^ 2) ^ 2 - (‖z‖ ^ 2) ^ 2) := by
    have hnorm : ‖(b : ℂ)‖ = b := by rw [Complex.norm_real,Real.norm_eq_abs, abs_of_pos hb']
    rw [← show ‖(b : ℂ) * D‖ = b * ‖D‖ by rw [norm_mul,hnorm], hD]
    have aux (w : ℂ) :
        ‖(b : ℂ) * (a : ℂ) ^ 2 - w‖ ^ 2 - ‖(b : ℂ) * w - (a : ℂ) ^ 2‖ ^ 2 =
          (b ^ 2 - 1) * ((a ^ 2) ^ 2 - ‖w‖ ^ 2) := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, pow_two, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [← norm_pow z 2]
    exact aux (z ^ 2)
  have he : ‖cover a b z‖ = ‖N‖ / ‖D‖ := norm_div _ _
  have hu : 0 ≤ (a ^ 2) ^ 2 - (‖z‖ ^ 2) ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hz 2) 2)
  have hv : 0 ≤ b ^ 2 - 1 := by nlinarith
  have hw : 0 < b * ‖D‖ := mul_pos hb' hd
  rw [he]
  constructor
  · apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg hv hu]
  · intro hza
    apply (div_eq_iff hd.ne').mpr
    rw [hza] at h
    nlinarith [norm_nonneg N]

private lemma cover_slit {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    (he : b + b⁻¹ = 2 * a ^ 2) {z : ℂ} (hz : ‖z‖ ≤ a) :
    cover a b z ∈ realSlit 1 ↔ z ∈ realSlit 1 := by
  have hb' : 0 < b := by linarith
  have hi : 0 < b⁻¹ := inv_pos.mpr hb'
  have hj := inv_lt_one_of_one_lt₀ hb
  have hl : a ^ 2 < b := by linarith
  have hm : b⁻¹ < a ^ 2 := by linarith
  rw [unit_square z]
  constructor
  · rintro ⟨him,hr⟩
    set t := (cover a b z).re
    have ht : cover a b z = (t : ℂ) := by
      apply Complex.ext
      · exact (Complex.ofReal_re t).symm
      · exact him.trans (Complex.ofReal_im t).symm
    have hc : -1 ≤ t ∧ t ≤ 1 := abs_le.mp hr
    have hpos : 0 < b + t * b⁻¹ := by nlinarith [mul_le_mul_of_nonneg_right hc.1 hi.le]
    have hs : (t + 1) * a ^ 2 ≤ b + t * b⁻¹ := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr hm.le)]
    refine ⟨(t + 1) * a ^ 2 / (b + t * b⁻¹),
      div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hpos.le,
      (div_le_one hpos).mpr hs, ?_⟩
    unfold cover at ht
    have ht' := (div_eq_iff (cover_den ha hb hz)).mp ht
    rw [Complex.ofReal_div, eq_div_iff (by exact_mod_cast hpos.ne')]
    push_cast at ht' ⊢
    linear_combination ht'
  · rintro ⟨x, hx, hu, heq⟩
    have hp : 0 < a ^ 2 - b⁻¹ * x := by nlinarith [mul_le_mul_of_nonneg_left hu hi.le]
    have h : cover a b z = (((b * x - a ^ 2) / (a ^ 2 - b⁻¹ * x) : ℝ) : ℂ) := by
      unfold cover
      rw [heq]
      push_cast
      rfl
    rw [h]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re, abs_le, le_div_iff₀ hp, div_le_iff₀ hp]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hj.trans hb).le) hx]
    · nlinarith [mul_nonneg (add_nonneg hb'.le hi.le) (sub_nonneg.mpr hu)]

/-- The image radius can be taken with arbitrarily large logarithm. -/
private lemma large (R T : ℝ) (hT : 0 < T) (hTR : T < R) (n : ℕ) :
    ∃ (a : ℝ) (F : ℂ → ℂ), 1 < a ∧
      (n + 1 : ℝ) * Real.log (R / T) ≤ Real.log a ∧
      ∀ z : ℂ, ‖z‖ ≤ R → AnalyticAt ℂ F z ∧ ‖F z‖ ≤ a ∧
        (‖z‖ = R → ‖F z‖ = a) ∧ (F z ∈ realSlit 1 ↔ z ∈ realSlit T) := by
  have hR : 1 < R / T := (one_lt_div hT).mpr hTR
  induction n with
  | zero =>
    refine ⟨R / T, fun z => z / (T : ℂ), hR, by simp, ?_⟩
    intro z hz
    have hn : ‖z / (T : ℂ)‖ = ‖z‖ / T := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    refine ⟨analyticAt_id.fun_div analyticAt_const (by exact_mod_cast hT.ne'),
      hn.trans_le (div_le_div_of_nonneg_right hz hT.le), fun h => hn.trans (by rw [h]), ?_⟩
    change ( (z / (T : ℂ)).im = 0 ∧ |(z / (T : ℂ)).re| ≤ 1) ↔ z.im = 0 ∧ |z.re| ≤ T
    rw [Complex.div_ofReal_im, Complex.div_ofReal_re, div_eq_zero_iff,
      abs_div,abs_of_pos hT,div_le_one hT,or_iff_left hT.ne']
  | succ n ih =>
    obtain ⟨a,F,ha,hl,hF⟩ := ih
    let b := a ^ 2 + Real.sqrt ((a ^ 2) ^ 2 - 1)
    have h₂ : a ^ 2 ≤ b := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hb : 1 < b := lt_of_lt_of_le (by nlinarith) h₂
    have hx : b + b⁻¹ = 2 * a ^ 2 := by
      have he : b * (2 * a ^ 2 - b) = 1 := by
        unfold b
        have hh : 1 < a ^ 2 := by nlinarith
        nlinarith [Real.sq_sqrt (show 0 ≤ (a ^ 2) ^ 2 - 1 by nlinarith)]
      have h : b⁻¹ = 2 * a ^ 2 - b := inv_eq_of_mul_eq_one_right he
      rw [h]
      ring
    refine ⟨b,cover a b ∘ F,hb,?_,?_⟩
    · have ht := Real.log_le_log (sq_pos_of_pos (zero_lt_one.trans ha)) h₂
      rw [Real.log_pow] at ht
      push_cast at ht ⊢
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.log_pos hR).le]
    · intro z hz
      obtain ⟨hf,hf',hs,hs'⟩ := hF z hz
      have han : AnalyticAt ℂ (cover a b) (F z) := by
        unfold cover
        apply AnalyticAt.fun_div
        · fun_prop
        · fun_prop
        · exact cover_den ha hb hf'
      exact ⟨han.comp hf,(cover_norm ha hb hf').1,
        fun h => (cover_norm ha hb hf').2 (hs h),(cover_slit ha hb hx hf').trans hs'⟩

private lemma circle_error {a : ℝ} (ha : 1 < a) {w : ℂ} (hw : ‖w‖ = a) :
    |1 - slitGreen w / Real.log a| ≤ Real.log 3 / Real.log a := by
  have ha' : 0 < a := zero_lt_one.trans ha
  have hl : Real.log a ≤ slitGreen w :=
    (Real.log_le_log ha' (le_add_of_nonneg_right (Real.sqrt_nonneg _))).trans
      (slit_green_lower_circle a ha.le w hw)
  have hu : slitGreen w ≤ Real.log 3 + Real.log a := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) ha'.ne']
    apply (slit_green_upper a w hw.le).trans
    apply Real.log_le_log (by positivity)
    nlinarith [Real.sq_sqrt (show 0 ≤ a ^ 2 + 1 by positivity)]
  have hp := Real.log_pos ha
  rw [abs_of_nonpos (sub_nonpos.mpr ((one_le_div hp).mpr hl)), neg_sub,
    sub_le_iff_le_add]
  calc
    _ ≤ (Real.log 3 + Real.log a) / Real.log a := div_le_div_of_nonneg_right hu hp.le
    _ = _ := by rw [add_div,div_self hp.ne']

private lemma compose {f : ℂ → ℝ} {F : ℂ → ℂ} {z : ℂ}
    (hf : HarmonicAt f (F z)) (hF : AnalyticAt ℂ F z) : HarmonicAt (f ∘ F) z := by
  obtain ⟨r,hr,hs⟩ := isOpen_iff.mp (isOpen_setOfPred_harmonicAt f) (F z) hf
  have hh : HarmonicOnNhd f (ball (F z) r) := fun _ ht => hs ht
  obtain ⟨G,hG,he⟩ := hh.exists_analyticOnNhd_ball_re_eq
  have hl : (fun t => ((G ∘ F) t).re) =ᶠ[𝓝 z] f ∘ F := by
    filter_upwards [hF.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)] with t ht
    exact he ht
  exact (harmonicAt_congr_nhds hl).mp ((hG _ (mem_ball_self hr)).comp hF).harmonicAt_re

private lemma slit_inside {T R : ℝ} (hTR : T < R) {z : ℂ} (hz : z ∈ realSlit T) :
    z ∈ closedBall (0 : ℂ) R := by
  obtain ⟨hi,hx⟩ := hz
  have he : (z.re : ℂ) = z :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans hi.symm)
  rw [mem_closedBall,dist_zero_right,← he,Complex.norm_real,Real.norm_eq_abs]
  exact hx.trans hTR.le

private def Trial (R T ε : ℝ) (u : ℂ → ℝ) : Prop :=
  ContinuousOn u (closedBall 0 R) ∧ HarmonicOnNhd u (slitDisk R T) ∧
  (∀ z ∈ realSlit T, u z = 1) ∧ (∀ z : ℂ, ‖z‖ = R → |u z| ≤ ε)

private lemma approximate {R T : ℝ} (hT : 0 < T) (hTR : T < R) (ε : ℝ) (hε : 0 < ε) :
    ∃ u, Trial R T ε u := by
  have hl : 0 < Real.log (R / T) := Real.log_pos ((one_lt_div hT).mpr hTR)
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.log 3 / ε / Real.log (R / T))
  obtain ⟨a,F,ha,ha',hF⟩ := large R T hT hTR n
  have h : Real.log 3 / Real.log a ≤ ε := by
    rw [div_le_iff₀ (Real.log_pos ha),mul_comm,← div_le_iff₀ hε]
    have hn' := (div_lt_iff₀ hl).mp hn
    linarith
  let u := fun z => 1 - slitGreen (F z) / Real.log a
  refine ⟨u,?_,?_,?_,?_⟩
  · intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    exact (continuousAt_const.sub ((slit_green_continuous.continuousAt.comp
      (hF z hz).1.continuousAt).div_const _)).continuousWithinAt
  · intro z hz
    have he := hF z (mem_ball_zero_iff.mp hz.1).le
    have hg := compose (slit_green_harmonic (F z) (mt he.2.2.2.mp hz.2)) he.1
    have hd := (harmonicAt_const (1:ℝ)).sub (hg.const_smul (c := (Real.log a)⁻¹))
    convert hd using 1
    funext t
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,Function.comp_apply,div_eq_mul_inv]
    ring
  · intro z hz
    have hf := (hF z (mem_closedBall_zero_iff.mp (slit_inside hTR hz))).2.2.2.mpr hz
    simp [u,slit_green_zero_on_slit _ hf]
  · intro z hz
    exact (circle_error ha ((hF z hz.le).2.2.1 hz)).trans h

private lemma compare {R T ε δ : ℝ} {u v : ℂ → ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hu : Trial R T ε u) (hv : Trial R T δ v)
    (z : ℂ) (hz : z ∈ closedBall 0 R) : u z - v z ≤ ε + δ := by
  have hD : IsOpen (slitDisk R T) := isOpen_ball.sdiff (real_slit_isClosed T)
  have hcl : closure (slitDisk R T) ⊆ closedBall 0 R :=
    closure_minimal (fun _ ht => ball_subset_closedBall ht.1) isClosed_closedBall
  have bound (w : ℂ) (hw : w ∈ closedBall 0 R) (hn : w ∉ slitDisk R T) :
      u w - v w ≤ ε + δ := by
    by_cases he : w ∈ realSlit T
    · rw [hu.2.2.1 _ he, hv.2.2.1 _ he, sub_self]
      exact add_nonneg hε hδ
    · have hc : ‖w‖ = R := (mem_closedBall_zero_iff.mp hw).eq_or_lt.resolve_right
        fun h => hn ⟨mem_ball_zero_iff.mpr h, he⟩
      linarith [(abs_le.mp (hu.2.2.2 w hc)).2, (abs_le.mp (hv.2.2.2 w hc)).1]
  by_cases hm : z ∈ slitDisk R T
  · exact WP.External.V5Classical.harmonic_weak_maximum (slitDisk R T) (u - v)
      (ε + δ) hD (isBounded_ball.subset (fun _ h => h.1))
      (fun w hw => (hu.2.1 w hw).sub (hv.2.1 w hw))
      ((hu.1.sub hv.1).mono hcl)
      (fun w hw => bound w (hcl (frontier_subset_closure hw))
        (by rw [hD.frontier_eq] at hw; exact hw.2)) z hm
  · exact bound z hz hm

private theorem solve (R T : ℝ) (hT : 0 < T) (hTR : T < R) :
    ∃ ω : ℂ → ℝ, SlitDirichletWeight R T ω := by
  let e := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : 0 < e n := by unfold e; positivity
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu using fun n : ℕ => approximate hT hTR (e n) (hp n)
  have hc : UniformCauchySeqOn u atTop (closedBall 0 R) := by
    refine Metric.uniformCauchySeqOn_iff.mpr ?_
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N,fun m hm n hn z hz => ?_⟩
    rw [Real.dist_eq,abs_lt]
    have h₁ : e m < ε / 2 := hN m hm
    have h₂ : e n < ε / 2 := hN n hn
    constructor
    · linarith [compare (hp n).le (hp m).le (hu n) (hu m) z hz]
    · linarith [compare (hp m).le (hp n).le (hu m) (hu n) z hz]
  have hx : ∀ z : ℂ, ∃ w : ℝ, z ∈ closedBall 0 R → Tendsto (fun n => u n z) atTop (𝓝 w) := by
    intro z
    by_cases hz : z ∈ closedBall 0 R
    · obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq hz)
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0,fun h => (hz h).elim⟩
  choose ω hω using hx
  have hlim : TendstoUniformlyOn u ω atTop (closedBall 0 R) :=
    hc.tendstoUniformlyOn_of_tendsto hω
  refine ⟨ω,hlim.continuousOn (Eventually.of_forall (fun n => (hu n).1)).frequently,
    ?_,?_,?_⟩
  · intro z hz
    have hD : IsOpen (slitDisk R T) := isOpen_ball.sdiff (real_slit_isClosed T)
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hD z hz
    exact WP.V5.Local.ConformalWitness.AnchoredHull.harmonic_at_of_uniform_limit_on_disk
      z r hr u ω (Eventually.of_forall fun n x h => (hu n).2.1 x (hs h))
      (hlim.mono fun _ h => ball_subset_closedBall (hs h).1)
  · intro z hz
    apply tendsto_nhds_unique (hω z (slit_inside hTR hz))
    exact tendsto_const_nhds.congr (fun n => ((hu n).2.2.1 z hz).symm)
  · intro z hz
    apply tendsto_nhds_unique (hω z (mem_closedBall_zero_iff.mpr hz.le))
    have hl := tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n => -e n) atTop (𝓝 0) by simpa using he.neg) he
      (f := fun n => u n z) (fun n => (abs_le.mp ((hu n).2.2.2 z hz)).1)
      (fun n => (abs_le.mp ((hu n).2.2.2 z hz)).2)
    exact hl

end SlitApprox

/-- The continuous Dirichlet solution on the regular slit disk. -/
theorem exists_slit_dirichlet_weight (R T : ℝ) (hT : 0 < T) (hTR : T < R) :
    ∃ ω : ℂ → ℝ, SlitDirichletWeight R T ω := by
  exact SlitApprox.solve R T hT hTR

/-- A general bounded holomorphic function may have distinct boundary approaches;
limsup bounds along the slit domain supply the required limiting regularity. -/
theorem slit_two_constants (R T b B α : ℝ) (hT : 0 < T) (hTR : T < R)
    (hb : 0 < b) (hbB : b ≤ B) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ω : ℂ → ℝ) (hω : SlitDirichletWeight R T ω)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (slitDisk R T))
    (hbounded : ∃ M : ℝ, ∀ z ∈ slitDisk R T, ‖f z‖ ≤ M)
    (hslit : ∀ a ∈ realSlit T, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ z in 𝓝[slitDisk R T] a, ‖f z‖ ≤ b+ε)
    (houter : ∀ a : ℂ, ‖a‖ = R → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ z in 𝓝[slitDisk R T] a, ‖f z‖ ≤ B+ε)
    (z : ℂ) (hz : z ∈ slitDisk R T) (hα : α ≤ ω z) :
    ‖f z‖ ≤ Real.rpow b α*Real.rpow B (1-α) := by
  -- The stronger comparison uses the two boundary bounds alone.
  have _originalBounds := And.intro (And.intro hα0 hα1) hbounded
  exact WP.HigherOrder.V5.slit_two_constants_proved R T b B α hT hTR hb hbB
    ω hω f hf hslit houter z hz hα

/-- The paper's exact three geometries and finite Green constants, separately
from the classical two-constants theorem. Translations/scalings use the same
Dirichlet specification; the f-bound has no assumed harmonic-measure estimate. -/
theorem slit_propagation_complete :
    (∀ w : ℂ, ‖w‖ ≤ 1 → slitGreen w ≤ Real.log (1+Real.sqrt 2)) ∧
    (∀ w : ℂ, ‖w‖ = 4 → Real.log (4+Real.sqrt 15) ≤ slitGreen w) ∧
    Real.log (1+Real.sqrt 2)/Real.log (4+Real.sqrt 15) < 1/2 ∧
    (∀ ω : ℂ → ℝ, SlitDirichletWeight 4 1 ω →
      ∀ w : ℂ, ‖w‖ ≤ 1 → 1/2 ≤ ω w) ∧
    (∀ w : ℂ, ‖w‖ ≤ 2 → slitGreen w ≤ Real.log (2+Real.sqrt 5)) ∧
    (∀ w : ℂ, ‖w‖ = 16 → Real.log (16+Real.sqrt 255) ≤ slitGreen w) ∧
    1/2 < 1-Real.log (2+Real.sqrt 5)/Real.log (16+Real.sqrt 255) ∧
    (∀ ω : ℂ → ℝ, SlitDirichletWeight 16 1 (fun w => ω (w+1)) →
      ∀ z : ℂ, ‖z‖ ≤ 1 →
        1-Real.log (2+Real.sqrt 5)/Real.log (16+Real.sqrt 255) ≤ ω z) ∧
    (∀ w : ℂ, ‖w‖ ≤ 3/2 → slitGreen w < Real.log 4) ∧
    (∀ w : ℂ, ‖w‖ = 4 → Real.log 7 < slitGreen w) ∧
    1/4 < 1-Real.log 4/Real.log 7 ∧
    (∀ (ρ : ℝ) (ω : ℂ → ℝ), 0 < ρ →
      SlitDirichletWeight 4 1 (fun w => ω ((ρ/2:ℝ)*w+(ρ/2:ℝ))) →
      ∀ z : ℂ, ‖z‖ ≤ ρ/4 → 1-Real.log 4/Real.log 7 ≤ ω z) ∧
    (∀ (T b B : ℝ) (f : ℂ → ℂ), 0 < T → 0 < b → b ≤ B →
      AnalyticOnNhd ℂ f (Metric.closedBall 0 (4*T)) →
      (∀ z : ℂ, ‖z‖ ≤ 4*T → ‖f z‖ ≤ B) →
      (∀ s : ℝ, |s| ≤ T → ‖f (s:ℂ)‖ ≤ b) →
      ∀ t : ℝ, |t| ≤ T → ‖f ((t:ℂ)*Complex.I)‖ ≤ Real.sqrt (b*B)) := by
  exact WP.HigherOrder.V5.slit_propagation_complete_proved

end WP.V5.Task2.HigherOrder.Repr2
