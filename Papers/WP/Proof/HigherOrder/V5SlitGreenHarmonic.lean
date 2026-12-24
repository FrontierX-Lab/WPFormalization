import Papers.WP.Proof.HigherOrder.V5SlitGreenCharts

set_option maxHeartbeats 2400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter InnerProductSpace
open WP.V5.Task2.HigherOrder.Repr2
open scoped Topology ComplexConjugate

lemma slit_max_root_norm_gt_one (w : ℂ) (hw : w ∉ realSlit 1) :
    1 < max ‖w+Complex.sqrt (w^2-1)‖ ‖w-Complex.sqrt (w^2-1)‖ := by
  let q : ℂ := Complex.sqrt (w^2-1)
  have hp : ‖w+q‖*‖w-q‖=1 := by rw [←norm_mul,slit_reciprocal_roots,norm_one]
  by_contra hn
  have hm := max_le_iff.mp (not_lt.mp hn)
  have ha : ‖w+q‖=1 := by
    nlinarith [norm_nonneg (w+q),norm_nonneg (w-q),
      mul_nonneg (norm_nonneg (w+q)) (sub_nonneg.mpr hm.2)]
  have hb : ‖w-q‖=1 := by rw [ha,one_mul] at hp;exact hp
  have hu : w+q≠0 := norm_ne_zero_iff.mp (by rw [ha];norm_num)
  have hv : w-q=(w+q)⁻¹ := by
    apply mul_left_cancel₀ hu
    rw [slit_reciprocal_roots,mul_inv_cancel₀ hu]
  rw [Complex.inv_eq_conj ha] at hv
  have he : (w+q)+(w-q)=(2:ℂ)*w := by ring
  have hi : w.im=0 := by
    have ht := congrArg Complex.im he
    rw [hv] at ht
    norm_num [Complex.add_im,Complex.conj_im,Complex.mul_im] at ht
    linarith
  have hnorm : ‖w‖ ≤ 1 := by
    have ht := norm_add_le (w+q) (w-q)
    rw [he,norm_mul,Complex.norm_ofNat,ha,hb] at ht
    linarith
  exact hw ⟨hi,(Complex.abs_re_le_norm w).trans hnorm⟩

lemma slit_exists_dominant_root (w : ℂ) (hw : w ∉ realSlit 1) :
    ∃ q0 : ℂ,q0^2=w^2-1 ∧ 1 < ‖w+q0‖ := by
  rcases lt_max_iff.mp (slit_max_root_norm_gt_one w hw) with h | h
  · exact ⟨Complex.sqrt (w^2-1),slit_principal_sqrt_square _,h⟩
  · exact ⟨-Complex.sqrt (w^2-1),by rw [neg_sq,slit_principal_sqrt_square],by rwa [←sub_eq_add_neg]⟩

lemma slit_green_log_dominant (w q : ℂ) (hq : q^2=w^2-1) (hdom : 1 < ‖w+q‖) :
    slitGreen w=Real.log ‖w+q‖ := by
  have hprod : (w+q)*(w-q)=1 := by calc
    _=w^2-q^2 := by ring
    _=1 := by rw [hq];ring
  have hp : ‖w+q‖*‖w-q‖=1 := by rw [←norm_mul,hprod,norm_one]
  have hb : ‖w-q‖ ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdom.le) (norm_nonneg (w-q))]
  rw [slit_green_of_any_root w q hq,max_eq_left (hb.trans hdom.le)]

lemma slit_green_harmonic (w : ℂ) (hw : w ∉ realSlit 1) : HarmonicAt slitGreen w := by
  have hf : w^2-1≠0 := by
    intro hn
    have hs : w^2=(1:ℂ)^2 := by simpa only [one_pow] using sub_eq_zero.mp hn
    rcases eq_or_eq_neg_of_sq_eq_sq w 1 hs with he | he
    · apply hw
      rw [he]
      norm_num [realSlit]
    · apply hw
      rw [he]
      norm_num [realSlit]
  obtain ⟨q0,hq0,hdom⟩ := slit_exists_dominant_root w hw
  obtain ⟨q,hqa,hqv,hqsq⟩ := slit_local_root_chart w hf q0 hq0
  have hU : AnalyticAt ℂ (fun z:ℂ=>z+q z) w := analyticAt_id.add hqa
  have hUw : 1 < ‖w+q w‖ := by rwa [hqv]
  have hlog := hU.harmonicAt_log_norm (norm_pos_iff.mp (zero_lt_one.trans hUw))
  apply (harmonicAt_congr_nhds (f₁:=slitGreen) (f₂:=fun z:ℂ=>Real.log ‖z+q z‖) ?_).mpr hlog
  filter_upwards [hU.continuousAt.norm.tendsto.eventually (eventually_gt_nhds hUw)] with z hz
  exact slit_green_log_dominant z (q z) (hqsq z) hz

lemma slit_green_zero_on_slit (w : ℂ) (hw : w ∈ realSlit 1) : slitGreen w=0 := by
  let x : ℝ := w.re
  have hx : x^2 ≤ 1 := by
    have ht := abs_le.mp hw.2
    nlinarith only [ht.1,ht.2]
  have hwre : w=(x:ℂ) := by apply Complex.ext <;> simp [x,hw.1]
  let q : ℂ := (Real.sqrt (1-x^2):ℂ)*Complex.I
  have hs := Real.sq_sqrt (sub_nonneg.mpr hx)
  have hq : q^2=w^2-1 := by
    rw [hwre]
    dsimp only [q]
    rw [mul_pow,Complex.I_sq,←Complex.ofReal_pow,hs]
    push_cast
    ring
  have hnplus : ‖w+q‖=1 := by
    rw [hwre,Complex.norm_eq_sqrt_sq_add_sq]
    simp only [q,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,zero_add,hs]
    norm_num
  have hnminus : ‖w-q‖=1 := by
    rw [hwre,Complex.norm_eq_sqrt_sq_add_sq]
    simp only [q,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,zero_sub,neg_sq,hs]
    norm_num
  rw [slit_green_of_any_root w q hq,hnplus,hnminus,max_self,Real.log_one]

end WP.HigherOrder.V5
