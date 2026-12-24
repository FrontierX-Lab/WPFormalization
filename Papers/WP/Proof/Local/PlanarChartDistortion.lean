import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalExponentialComparison
/-! Uniform weak quasisymmetry of injective plane coordinates of bounded
differential distortion. Each annulus separating a pair of image points
must consume a fixed amount of area in the parameter disk. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology Real

namespace WP.V5.Spectral.PlanarCutoffs.LocalDistortion

private theorem crossing_ordered {f : ℝ → ℝ} (hf : Continuous f) {u v r s : ℝ}
    (huv : u ≤ v) (hr : f u ≤ r) (hs : s ≤ f v) (hrs : r < s) :
    ∃ a b : ℝ, u ≤ a ∧ a ≤ b ∧ b ≤ v ∧ f a = r ∧ f b = s ∧
      ∀ t ∈ Icc a b, r ≤ f t ∧ f t ≤ s := by
  let L := Icc u v ∩ f ⁻¹' {r}
  have hL : IsCompact L := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨a₀, h₀, he₀⟩ := intermediate_value_Icc huv hf.continuousOn ⟨hr, hrs.le.trans hs⟩
  obtain ⟨a, ha⟩ := hL.exists_isGreatest ⟨a₀, h₀, he₀⟩
  have har : f a = r := ha.1.2
  let H := Icc a v ∩ f ⁻¹' {s}
  have hH : IsCompact H := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨b₀, h₁, he₁⟩ := intermediate_value_Icc ha.1.1.2 hf.continuousOn
    ⟨har.trans_le hrs.le, hs⟩
  obtain ⟨b, hb⟩ := hH.exists_isLeast ⟨b₀, h₁, he₁⟩
  refine ⟨a, b, ha.1.1.1, hb.1.1.1, hb.1.1.2, har, hb.1.2, ?_⟩
  intro t ht
  constructor
  · by_contra! h
    obtain ⟨c, hc, he⟩ := intermediate_value_Icc (ht.2.trans hb.1.1.2) hf.continuousOn
      ⟨h.le, hrs.le.trans hs⟩
    have hca := ha.2 (show c ∈ L from
      ⟨⟨(ha.1.1.1.trans ht.1).trans hc.1, hc.2⟩, he⟩)
    exact h.ne (((ht.1.antisymm (hc.1.trans hca)) ▸ har) : f t = r)
  · by_contra! h
    obtain ⟨c, hc, he⟩ := intermediate_value_Icc ht.1 hf.continuousOn ⟨har.trans_le hrs.le, h.le⟩
    have hbc := hb.2 (show c ∈ H from ⟨⟨hc.1, (hc.2.trans ht.2).trans hb.1.1.2⟩, he⟩)
    exact h.ne (by rw [ht.2.antisymm (hbc.trans hc.2)]; exact
      (show f b = s from hb.1.2).symm)

private theorem crossing {f : ℝ → ℝ} (hf : Continuous f) {u v r : ℝ}
    (hu : u ∈ Icc (-π) π) (hv : v ∈ Icc (-π) π)
    (hr : 0 < r) (h₁ : f u ≤ r) (h₂ : 2 * r ≤ f v) :
    ∃ a b : ℝ, -π ≤ a ∧ a ≤ b ∧ b ≤ π ∧ r ≤ |f b - f a| ∧
      ∀ t ∈ Icc a b, r ≤ f t ∧ f t ≤ 2 * r := by
  rcases le_total u v with h | h
  · obtain ⟨a, b, h₃, h₄, h₅, ha, hb, hh⟩ := crossing_ordered hf h h₁ h₂ (by linarith)
    refine ⟨a, b, hu.1.trans h₃, h₄, h₅.trans hv.2, ?_, hh⟩
    rw [hb, ha, two_mul, add_sub_cancel_right, abs_of_pos hr]
  obtain ⟨a, b, h₃, h₄, h₅, ha, hb, hh⟩ :=
    crossing_ordered hf.neg h (neg_le_neg h₂) (neg_le_neg h₁) (by linarith)
  simp only [Pi.neg_apply, neg_inj, neg_le_neg_iff] at ha hb hh
  refine ⟨a, b, hv.1.trans h₃, h₄, h₅.trans hu.2, ?_, fun t ht => (hh t ht).symm⟩
  rw [abs_sub_comm, hb, ha, two_mul, add_sub_cancel_right, abs_of_pos hr]

private theorem circle_extremes {F : ℂ → ℂ} {t : ℝ} (ht : 0 < t)
    (hf : ContinuousOn F (closedBall 0 t)) (ho : IsOpen (F '' ball 0 t))
    {w z : ℂ} (hw : w ∉ F '' closedBall 0 t) (hz : z ∈ closedBall (0 : ℂ) t)
    (hfar : 0 < dist (F z) (F 0)) :
    ∃ x y : ℂ, ‖x‖ = t ∧ ‖y‖ = t ∧ dist (F x) (F 0) ≤ 2 * dist w (F 0) ∧
      dist (F z) (F 0) ≤ dist (F y) (F 0) := by
  have h₀ : (0 : ℂ) ∈ closedBall 0 t := mem_closedBall_self ht.le
  have hk := isCompact_closedBall (0 : ℂ) t
  obtain ⟨x, hx, hmin⟩ := hk.exists_isMinOn ⟨0, h₀⟩
    (f := fun x => dist (F x) w) (fun x hx => (hf x hx).dist continuousWithinAt_const)
  obtain ⟨y, hy, hmax⟩ := hk.exists_isMaxOn ⟨0, h₀⟩
    (f := fun x => dist (F x) (F 0)) (fun x hx => (hf x hx).dist continuousWithinAt_const)
  have hmin' : dist (F x) w ≤ dist (F 0) w := hmin h₀
  have hmax' : dist (F z) (F 0) ≤ dist (F y) (F 0) := hmax hz
  refine ⟨x, y, ?_, ?_, ?_, hmax'⟩
  · have hpos : dist (F x) w ≠ 0 := dist_ne_zero.mpr fun he => hw ⟨x, hx, he⟩
    rw [← dist_zero_right]
    refine (mem_closedBall.mp hx).antisymm (le_of_not_gt ?_)
    intro h
    have hm : F x ∈ closure (ball w (dist (F x) w)) := by
      rw [closure_ball w hpos]
      exact mem_closedBall.mpr le_rfl
    obtain ⟨_, ⟨p, hp, rfl⟩, hl⟩ := _root_.mem_closure_iff.mp hm (F '' ball 0 t) ho
      ⟨x, mem_ball.mpr h, rfl⟩
    exact (mem_ball.mp hl).not_ge (hmin (ball_subset_closedBall hp))
  · have hpos : 0 < dist (F y) (F 0) := hfar.trans_le hmax'
    rw [← dist_zero_right]
    refine (mem_closedBall.mp hy).antisymm (le_of_not_gt ?_)
    intro h
    have hm : F y ∈ closure (closedBall (F 0) (dist (F y) (F 0)))ᶜ := by
      rw [closure_compl, interior_closedBall _ hpos.ne']
      exact fun h => lt_irrefl _ (mem_ball.mp h)
    obtain ⟨_, ⟨p, hp, rfl⟩, hl⟩ := _root_.mem_closure_iff.mp hm (F '' ball 0 t) ho
      ⟨y, mem_ball.mpr h, rfl⟩
    exact hl (mem_closedBall.mpr (hmax (ball_subset_closedBall hp)))
  rw [dist_comm] at hmin'
  linarith [dist_triangle (F x) w (F 0), dist_comm w (F 0), dist_comm w (F x)]

private def point (t θ : ℝ) : ℂ := t * Complex.exp (θ * Complex.I)

private lemma norm_point {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : ‖point t θ‖ = t := by
  rw [point, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg ht,
    mul_one]

private lemma point_arg {x : ℂ} {t : ℝ} (hx : ‖x‖ = t) : point t x.arg = x := by
  rw [← hx, point, Complex.norm_mul_exp_arg_mul_I]

private lemma point_hasDerivAt (t θ : ℝ) :
    HasDerivAt (point t) (point t θ * Complex.I) θ := by
  have h : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 θ := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := θ))
  simpa only [one_mul, mul_assoc, point] using!
    ((h.mul_const Complex.I).cexp.const_mul (t : ℂ))

private lemma variation_lower {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) {r a b : ℝ}
    (hr : 0 < r) (ha : -π ≤ a) (hab : a ≤ b) (hb : b ≤ π)
    (hsep : r ≤ dist (γ b) (γ a)) (g : ℝ → ℝ≥0∞)
    (hg : ∀ θ ∈ Icc a b, ENNReal.ofReal (‖deriv γ θ‖ / r) ≤ g θ) :
    1 ≤ ∫⁻ θ in Ioo (-π) π, g θ := by
  have hd : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have heq : ∫ t in a..b, deriv γ t = γ b - γ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hγ.differentiable one_ne_zero t).hasDerivAt) (hd.intervalIntegrable a b)
  have hl : r ≤ ∫ t in a..b, ‖deriv γ t‖ := by
    rw [dist_eq_norm, ← heq] at hsep
    exact hsep.trans (intervalIntegral.norm_integral_le_integral_norm hab)
  rw [intervalIntegral.integral_of_le hab] at hl
  have hl' : 1 ≤ ∫ θ in Ioc a b, ‖deriv γ θ‖ / r := by
    rw [integral_div, le_div_iff₀ hr, one_mul]
    exact hl
  calc
    1 ≤ ENNReal.ofReal (∫ θ in Ioc a b, ‖deriv γ θ‖ / r) := by
      simpa using ENNReal.ofReal_le_ofReal hl'
    _ = ∫⁻ θ in Ioc a b, ENNReal.ofReal (‖deriv γ θ‖ / r) :=
      ofReal_integral_eq_lintegral_ofReal ((hd.norm.div_const r).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) (Eventually.of_forall fun θ => div_nonneg (norm_nonneg _) hr.le)
    _ ≤ ∫⁻ θ in Ioc a b, g θ := lintegral_mono_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => hg θ (Ioc_subset_Icc_self hθ))
    _ ≤ ∫⁻ θ in Ioc (-π) π, g θ := lintegral_mono_set (Ioc_subset_Ioc ha hb)
    _ = _ := by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma radial_lower {g : ℂ → ℝ≥0∞} (hg : Measurable g)
    (hl : ∀ t ∈ Icc 1 2, 1 ≤ ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal t * g (point t θ)) :
    1 ≤ ∫⁻ z, g z := by
  have hp : Measurable (fun p : ℝ × ℝ => point p.1 p.2) := by
    unfold point
    fun_prop
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g (point p.1 p.2)) :=
    measurable_fst.ennreal_ofReal.mul (hg.comp hp)
  rw [← Complex.lintegral_comp_polarCoord_symm]
  calc
    1 = ∫⁻ _ : ℝ in Icc 1 2, (1 : ℝ≥0∞) := by
      rw [setLIntegral_const, Real.volume_Icc]
      norm_num
    _ ≤ ∫⁻ t in Icc (1 : ℝ) 2, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal t * g (point t θ) :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono hl)
    _ = ∫⁻ p in Icc (1 : ℝ) 2 ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * g (point p.1 p.2) :=
      (setLIntegral_prod _ hm.aemeasurable).symm
    _ ≤ ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * g (point p.1 p.2) :=
      lintegral_mono_set (fun p hp => ⟨lt_of_lt_of_le zero_lt_one hp.1.1, hp.2⟩)
    _ = _ := by
      simp only [point, Complex.exp_ofReal_mul_I, Complex.polarCoord_symm_apply, smul_eq_mul]
      rfl

private def band (F : ℂ → ℂ) (r : ℝ) : Set ℂ :=
  closedBall 0 2 ∩ (fun x => dist (F x) (F 0)) ⁻¹' Icc r (2 * r)

private lemma band_measurable {F : ℂ → ℂ} (hf : ContinuousOn F (closedBall 0 2)) (r : ℝ) :
    MeasurableSet (band F r) := by
  have hc : ContinuousOn (fun x => dist (F x) (F 0)) (closedBall 0 2) := fun x hx =>
    (hf x hx).dist continuousWithinAt_const
  exact (hc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Icc).measurableSet

private lemma density_bound {r t K v D : ℝ} (hr : 0 < r) (ht : t ∈ Icc 1 2) (hK : 0 < K)
    (hd : 0 ≤ D) (hv : v ^ 2 ≤ K * D * t ^ 2) :
    v / r ≤ 8 * π * K + 1 / (8 * π * r ^ 2) * D := by
  have hv' : v ^ 2 ≤ 4 * K * D := hv.trans (by
    have htt : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
    linarith [mul_le_mul_of_nonneg_left htt (mul_nonneg hK.le hd)])
  have hm : 0 ≤ (v - 16 * π * r * K) ^ 2 := sq_nonneg _
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < 4 * K by positivity)
  nlinarith only [hm, hv']

private lemma band_lower {F : ℂ → ℂ} {K : ℝ} (hK : 0 < K)
    (hf : ∀ x ∈ closedBall 0 2, ContDiffAt ℝ 1 F x)
    (ho : ∀ t ∈ Icc 1 2, IsOpen (F '' ball 0 t))
    (hd : ∀ x ∈ closedBall 0 2, x ≠ 0 → ∀ v : ℂ,
      ‖fderiv ℝ F x v‖ ^ 2 ≤ K * |(fderiv ℝ F x).det| * ‖v‖ ^ 2)
    {w z : ℂ} (hw : w ∉ F '' closedBall 0 2) (hz : z ∈ closedBall (0 : ℂ) 1)
    {r : ℝ} (hr : 0 < r) (h₁ : 2 * dist w (F 0) ≤ r) (h₂ : 2 * r ≤ dist (F z) (F 0)) :
    1 ≤ ∫⁻ x in band F r, ENNReal.ofReal (8 * π * K) +
      ENNReal.ofReal (1 / (8 * π * r ^ 2)) * ENNReal.ofReal |(fderiv ℝ F x).det| := by
  classical
  have hc : ContinuousOn F (closedBall 0 2) := fun x hx =>
    (hf x hx).continuousAt.continuousWithinAt
  let f := fun x => 8 * π * K + 1 / (8 * π * r ^ 2) * |(fderiv ℝ F x).det|
  have hmm : Measurable ((band F r).indicator f) := by
    have hh : ContinuousOn f (band F r) := by
      intro x hx
      have ht : ContinuousAt (fun p => (fderiv ℝ F p).det) x :=
        ContinuousLinearMap.continuous_det.continuousAt.comp
          ((hf x hx.1).continuousAt_fderiv one_ne_zero)
      exact (continuousAt_const.add (continuousAt_const.mul ht.abs)).continuousWithinAt
    exact hh.measurable_piecewise continuousOn_const (band_measurable hc r)
  have hm : Measurable ((band F r).indicator (fun x => ENNReal.ofReal (8 * π * K) +
      ENNReal.ofReal (1 / (8 * π * r ^ 2)) * ENNReal.ofReal |(fderiv ℝ F x).det|)) := by
    convert hmm.ennreal_ofReal using 1
    ext x
    by_cases hx : x ∈ band F r
    · simp only [Set.indicator_of_mem hx, f]
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (8 * π * r ^ 2))]
    · simp [hx]
  rw [← lintegral_indicator (band_measurable hc r)]
  apply radial_lower hm
  intro t ht
  have ht' : 0 < t := zero_lt_one.trans_le ht.1
  have hsub : closedBall (0 : ℂ) t ⊆ closedBall 0 2 := closedBall_subset_closedBall ht.2
  have hp : ∀ u, point t u ∈ closedBall (0 : ℂ) 2 := by
    intro u
    rw [mem_closedBall, dist_zero_right, norm_point ht'.le]
    exact ht.2
  obtain ⟨x, y, hx, hy, hw', hz'⟩ := circle_extremes ht' (hc.mono hsub) (ho t ht)
    (fun h => hw (Set.image_mono hsub h)) (closedBall_subset_closedBall ht.1 hz)
    (by linarith)
  let γ := F ∘ point t
  have hγ : ContDiff ℝ 1 γ := by
    have h₀ : ContDiff ℝ 1 (point t) := by
      change ContDiff ℝ 1 (fun θ => (t : ℂ) * Complex.exp (Complex.ofRealCLM θ * Complex.I))
      fun_prop
    exact contDiff_iff_contDiffAt.mpr fun u => (hf _ (hp u)).comp u h₀.contDiffAt
  have harg : ∀ p : ℂ, p.arg ∈ Icc (-π) π :=
    fun p => ⟨(Complex.neg_pi_lt_arg p).le, Complex.arg_le_pi p⟩
  obtain ⟨a, b, ha, hab, hb, hsep, hmem⟩ := crossing
    (hγ.continuous.dist (continuous_const (y := F 0))) (harg x) (harg y) hr
    (by simp only [γ, Function.comp_apply, point_arg hx]; exact hw'.trans h₁)
    (by simp only [γ, Function.comp_apply, point_arg hy]; exact h₂.trans hz')
  refine variation_lower hγ hr ha hab hb (hsep.trans (abs_dist_sub_le _ _ _)) _ ?_
  intro θ hθ
  have hmθ : point t θ ∈ band F r := ⟨hp θ, hmem θ hθ⟩
  have he : deriv γ θ = fderiv ℝ F (point t θ) (point t θ * Complex.I) :=
    (((hf _ (hp θ)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt θ
      (point_hasDerivAt t θ)).deriv
  have htθ := hd _ (hp θ) (norm_pos_iff.mp (by rwa [norm_point ht'.le])) (point t θ * Complex.I)
  rw [norm_mul, Complex.norm_I, mul_one, norm_point ht'.le] at htθ
  rw [he, Set.indicator_of_mem hmθ]
  apply le_trans _ (le_mul_of_one_le_left' (show 1 ≤ ENNReal.ofReal t by
    simpa using ENNReal.ofReal_le_ofReal ht.1))
  have he' := ENNReal.ofReal_le_ofReal (density_bound hr ht hK (abs_nonneg _) htθ)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (8 * π * r ^ 2))] at he'
  exact he'

private lemma band_area {F : ℂ → ℂ} {K : ℝ} (hK : 0 < K)
    (hf : ∀ x ∈ closedBall 0 2, ContDiffAt ℝ 1 F x)
    (hi : InjOn F (closedBall 0 2))
    (ho : ∀ t ∈ Icc 1 2, IsOpen (F '' ball 0 t))
    (hd : ∀ x ∈ closedBall 0 2, x ≠ 0 → ∀ v : ℂ,
      ‖fderiv ℝ F x v‖ ^ 2 ≤ K * |(fderiv ℝ F x).det| * ‖v‖ ^ 2)
    {w z : ℂ} (hw : w ∉ F '' closedBall 0 2) (hz : z ∈ closedBall (0 : ℂ) 1)
    {r : ℝ} (hr : 0 < r) (h₁ : 2 * dist w (F 0) ≤ r) (h₂ : 2 * r ≤ dist (F z) (F 0)) :
    1 / (16 * π * K) ≤ volume.real (band F r) := by
  have hvol := band_lower hK hf ho hd hw hz hr h₁ h₂
  have hc : ContinuousOn F (closedBall 0 2) := fun x hx =>
    (hf x hx).continuousAt.continuousWithinAt
  have hsub : band F r ⊆ closedBall (0 : ℂ) 2 := inter_subset_left
  have hCOV := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (band_measurable hc r) (f := F) (f' := fderiv ℝ F)
    (fun x hx => ((hf x (hsub hx)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
    (hi.mono hsub) (fun _ => 1)
  simp only [setLIntegral_const, one_mul, mul_one] at hCOV
  have him : F '' band F r ⊆ closedBall (F 0) (2 * r) := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_closedBall.mpr hx.2.2
  rw [lintegral_add_left measurable_const, setLIntegral_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hCOV] at hvol
  have hl := hvol.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (measure_mono (μ := volume) him) (zero_le)))
  have hfin : volume (band F r) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hsub)
  have hf₁ : ENNReal.ofReal (8 * π * K) * volume (band F r) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hf₂ : ENNReal.ofReal (1 / (8 * π * r ^ 2)) * volume (closedBall (F 0) (2 * r)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  have hb := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf₁, hf₂⟩) hl
  rw [ENNReal.toReal_one, ENNReal.toReal_add hf₁ hf₂,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), Complex.volume_closedBall, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal] at hb
  rw [show (NNReal.pi : ℝ) = π from rfl,
    show 1 / (8 * π * r ^ 2) * ((2 * r) ^ 2 * π) = 1 / 2 by field_simp; ring] at hb
  rw [div_le_iff₀ (by positivity), measureReal_def]
  linarith

/-- Uniform control in plane coordinates. The factor depends only on the
differential distortion and applies to every point omitted by the whole disk. -/
theorem weak_quasisymmetry (K : ℝ) (hK : 0 < K) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ F : ℂ → ℂ,
    (∀ x ∈ closedBall 0 2, ContDiffAt ℝ 1 F x) → InjOn F (closedBall 0 2) →
    (∀ t ∈ Icc 1 2, IsOpen (F '' ball 0 t)) →
    (∀ x ∈ closedBall 0 2, x ≠ 0 → ∀ v : ℂ,
      ‖fderiv ℝ F x v‖ ^ 2 ≤ K * |(fderiv ℝ F x).det| * ‖v‖ ^ 2) →
    ∀ w ∉ F '' closedBall 0 2, ∀ z ∈ closedBall (0 : ℂ) 1,
      dist (F z) (F 0) ≤ A * dist w (F 0) := by
  let a := 1 / (16 * π * K)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (volume.real (closedBall (0 : ℂ) 2) / a)
  refine ⟨4 * 3 ^ N, one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by norm_num)), ?_⟩
  intro F hf hi ho hd w hw z hz
  by_contra! hfail
  have hw' : 0 < dist w (F 0) := dist_pos.mpr fun he =>
    hw ⟨0, mem_closedBall_self (by norm_num), he.symm⟩
  have hc : ContinuousOn F (closedBall 0 2) := fun x hx =>
    (hf x hx).continuousAt.continuousWithinAt
  let r := fun i : ℕ => 2 * dist w (F 0) * 3 ^ i
  let S := fun i => band F (r i)
  have hr : ∀ i, 0 < r i := by intro i; unfold r; positivity
  have hr' : Monotone r := fun _ _ h => mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) h) (by positivity)
  have hstep : ∀ i j : ℕ, i < j → 2 * r i < r j := by
    intro i j hij
    have he : r (i + 1) = 3 * r i := by unfold r; rw [pow_succ]; ring
    exact lt_of_lt_of_le (by rw [he]; linarith [hr i]) (hr' (Nat.succ_le_of_lt hij))
  have hdisj : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint S := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hstep i j h).not_ge (hy.2.1.trans hx.2.2)
    · exact (hstep j i h).not_ge (hx.2.1.trans hy.2.2)
  have hsmall : ∀ i, S i ⊆ closedBall (0 : ℂ) 2 := fun _ => inter_subset_left
  have hm : ∀ i, MeasurableSet (S i) := fun i => band_measurable hc (r i)
  have hsub : (⋃ i ∈ Finset.range N, S i) ⊆ closedBall (0 : ℂ) 2 := by
    simp only [iUnion_subset_iff]
    exact fun i _ => hsmall i
  have hbudget := measureReal_mono (μ := volume) hsub measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hdisj (fun i _ => hm i)
    (fun i _ => ne_top_of_le_ne_top measure_closedBall_lt_top.ne
      (measure_mono (hsmall i)))] at hbudget
  have hlow : ∀ i ∈ Finset.range N, a ≤ volume.real (S i) := by
    intro i hi'
    apply band_area hK hf hi ho hd hw hz (hr i)
    · simpa [r] using hr' (Nat.zero_le i)
    have hh : 2 * r N = 4 * 3 ^ N * dist w (F 0) := by unfold r; ring
    exact (mul_le_mul_of_nonneg_left (hr' (Finset.mem_range.mp hi').le)
      (by norm_num : (0 : ℝ) ≤ 2)).trans (hh.trans_le hfail.le)
  have hsum := (Finset.sum_le_sum hlow).trans hbudget
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  exact ((div_lt_iff₀ ha).mp hN).not_ge hsum

end WP.V5.Spectral.PlanarCutoffs.LocalDistortion
