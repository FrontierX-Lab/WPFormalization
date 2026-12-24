import Papers.WP.Proof.Analysis.MetricRelaxation
import Papers.WP.Proof.External.HyperbolicSurfacePacking
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Comparison of the intrinsic Poincaré slope with the conformal
differential in a real-valued upper half-plane chart. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter Set WP.Analysis.MetricRelaxation
open scoped ENNReal UpperHalfPlane Topology

/-- The metric factor at an interior point of the original hyperbolic
plane is the inverse of the height. -/
theorem tendsto_euclideanDistance_div_hyperbolicDistance (x : ℍ) :
    Tendsto (fun y : ℍ => dist (y : ℂ) (x : ℂ) / dist y x)
      (𝓝[≠] x) (𝓝 x.im) := by
  let a (y : ℍ) := dist (y : ℂ) (x : ℂ) / (2 * Real.sqrt (y.im * x.im))
  have hheight : Continuous (fun y : ℍ => Real.sqrt (y.im * x.im)) :=
    Real.continuous_sqrt.comp
      ((Complex.continuous_im.comp UpperHalfPlane.continuous_coe).mul continuous_const)
  have hheight_lim :
      Tendsto (fun y : ℍ => Real.sqrt (y.im * x.im)) (𝓝 x) (𝓝 x.im) := by
    simpa [Real.sqrt_mul_self x.im_pos.le] using hheight.tendsto x
  have hdist : Tendsto (fun y : ℍ => dist (y : ℂ) (x : ℂ)) (𝓝 x) (𝓝 0) := by
    simpa using (UpperHalfPlane.continuous_coe.dist
      (continuous_const (y := (x : ℂ)))).tendsto x
  have ha₀ : Tendsto a (𝓝 x) (𝓝 0) := by
    have hd := hdist.div (tendsto_const_nhds.mul hheight_lim)
      (by positivity : 2 * x.im ≠ 0)
    change Tendsto a (𝓝 x) (𝓝 (0 / (2 * x.im))) at hd
    simpa using hd
  have hane (y : ℍ) (hy : y ≠ x) : a y ≠ 0 := by
    have hc : (y : ℂ) ≠ (x : ℂ) := fun h => hy (UpperHalfPlane.coe_inj.mp h)
    exact div_ne_zero (dist_ne_zero.mpr hc) (by positivity)
  have ha : Tendsto a (𝓝[≠] x) (𝓝[≠] (0 : ℝ)) := by
    have hne : ∀ᶠ y : ℍ in 𝓝[≠] x, a y ∈ ({0} : Set ℝ)ᶜ := by
      filter_upwards [self_mem_nhdsWithin (a := x) (s := ({x} : Set ℍ)ᶜ)] with y hy
      exact mem_compl_singleton_iff.mpr (hane y (mem_compl_singleton_iff.mp hy))
    exact tendsto_inf.2 ⟨ha₀.mono_left nhdsWithin_le_nhds, tendsto_principal.mpr hne⟩
  have hs : Tendsto (fun t : ℝ => Real.arsinh t / t) (𝓝[≠] 0) (𝓝 1) := by
    have hslope := (Real.hasDerivAt_arsinh 0).tendsto_slope
    convert hslope using 1
    · funext t
      simp [slope_def_field]
    · norm_num
  have hratio := hheight_lim.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  have h := hratio.div (hs.comp ha) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyx : y ≠ x := mem_compl_singleton_iff.mp hy
  have haz := hane y hyx
  have hsaz : Real.arsinh (a y) ≠ 0 := by
    intro hz
    apply haz
    rw [← Real.sinh_arsinh (a y), hz, Real.sinh_zero]
  change Real.sqrt (y.im * x.im) / (Real.arsinh (a y) / a y) =
    dist (y : ℂ) (x : ℂ) / dist y x
  rw [UpperHalfPlane.dist_eq]
  change Real.sqrt (y.im * x.im) / (Real.arsinh (a y) / a y) =
    dist (y : ℂ) (x : ℂ) / (2 * Real.arsinh (a y))
  have hsqrt : Real.sqrt (y.im * x.im) ≠ 0 := by positivity
  rw [div_div_eq_mul_div]
  apply (div_eq_div_iff hsaz (mul_ne_zero two_ne_zero hsaz)).mpr
  dsimp [a] at *
  field_simp

/-- A bound on punctured difference quotients bounds the intrinsic
pointwise slope defined by the shrinking balls. -/
theorem localSlope_le_of_eventually_ratio_le {X : Type*} [MetricSpace X]
    {f : X → ℝ} {x : X} {c : ℝ≥0∞}
    (h : ∀ᶠ y in 𝓝[≠] x, ENNReal.ofReal (|f y - f x| / dist y x) ≤ c) :
    localSlope f x ≤ c := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp h
  apply (iInf_le _ (⟨r, hr⟩ : {r : ℝ // 0 < r})).trans
  apply iSup_le
  rintro ⟨y, hne, hd⟩
  exact hball ⟨Metric.mem_ball.mpr hd, hne⟩

/-- For a real-valued differentiable chart function the intrinsic slope is
bounded by the operator norm of its Euclidean differential times the
height, using the original Poincaré distance. -/
theorem upperHalfPlane_localSlope_le_differential {F : ℂ → ℝ} {x : ℍ}
    {D : ℂ →L[ℝ] ℝ} (hF : HasFDerivAt F D (x : ℂ)) :
    localSlope (fun y : ℍ => F (y : ℂ)) x ≤ ENNReal.ofReal (x.im * ‖D‖) := by
  have hc : Continuous (fun ε : ℝ => ENNReal.ofReal ((x.im + ε) * (‖D‖ + ε))) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal ((x.im + ε) * (‖D‖ + ε)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (x.im * ‖D‖))) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε₀ : 0 < ε := hε
  apply localSlope_le_of_eventually_ratio_le
  have hsmall := hF.isLittleO.def hε₀
  have hsmall' : ∀ᶠ y : ℍ in 𝓝[≠] x,
      ‖F (y : ℂ) - F (x : ℂ) - D ((y : ℂ) - (x : ℂ))‖ ≤
        ε * ‖(y : ℂ) - (x : ℂ)‖ :=
    ((UpperHalfPlane.continuous_coe.tendsto x).mono_left nhdsWithin_le_nhds).eventually hsmall
  filter_upwards [hsmall', (tendsto_euclideanDistance_div_hyperbolicDistance x).eventually_lt_const
    (lt_add_of_pos_right x.im hε₀)] with y hy hdist
  apply ENNReal.ofReal_le_ofReal
  have hnorm : |F (y : ℂ) - F (x : ℂ)| ≤ (‖D‖ + ε) * dist (y : ℂ) (x : ℂ) := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    calc
      _ = ‖(F (y : ℂ) - F (x : ℂ) - D ((y : ℂ) - (x : ℂ))) +
          D ((y : ℂ) - (x : ℂ))‖ := by rw [sub_add_cancel]
      _ ≤ ε * ‖(y : ℂ) - (x : ℂ)‖ + ‖D‖ * ‖(y : ℂ) - (x : ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add hy (D.le_opNorm _))
      _ = _ := by ring
  calc
    _ ≤ ((‖D‖ + ε) * dist (y : ℂ) (x : ℂ)) / dist y x :=
      div_le_div_of_nonneg_right hnorm dist_nonneg
    _ = (dist (y : ℂ) (x : ℂ) / dist y x) * (‖D‖ + ε) := by ring
    _ ≤ (x.im + ε) * (‖D‖ + ε) :=
      mul_le_mul_of_nonneg_right hdist.le (by positivity)

private theorem directional_slope_bound {F : ℂ → ℝ} {x : ℍ}
    {D : ℂ →L[ℝ] ℝ} (hF : HasFDerivAt F D (x : ℂ)) {v : ℂ} (hv : v ≠ 0) :
    ENNReal.ofReal (x.im * (|D v| / ‖v‖)) ≤ localSlope (fun z : ℍ => F (z : ℂ)) x := by
  let line (t : ℝ) : ℂ := (x : ℂ) + t • v
  let path (t : ℝ) : ℍ := UpperHalfPlane.ofComplex (line t)
  have hline : HasDerivAt line v 0 := by
    simpa only [line, id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (x : ℂ)
  have hline_lim : Tendsto line (𝓝 0) (𝓝 (x : ℂ)) := by
    simpa [line] using hline.continuousAt.tendsto
  have hpath_eq : ∀ᶠ t : ℝ in 𝓝 0, (path t : ℂ) = line t :=
    hline_lim.eventually (UpperHalfPlane.eventuallyEq_coe_comp_ofComplex x.im_pos)
  have hpath : Tendsto path (𝓝 0) (𝓝 x) := by
    apply UpperHalfPlane.isEmbedding_coe.isInducing.tendsto_nhds_iff.mpr
    exact hline_lim.congr' (hpath_eq.mono fun t ht => ht.symm)
  have hpath_eq' : ∀ᶠ t : ℝ in 𝓝[>] 0, (path t : ℂ) = line t :=
    (hline_lim.mono_left nhdsWithin_le_nhds).eventually
      (UpperHalfPlane.eventuallyEq_coe_comp_ofComplex x.im_pos)
  have hpath_punctured : Tendsto path (𝓝[>] 0) (𝓝[≠] x) := by
    refine tendsto_inf.mpr ⟨hpath.mono_left nhdsWithin_le_nhds, tendsto_principal.mpr ?_⟩
    filter_upwards [hpath_eq',
      self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht hpos
    apply mem_compl_singleton_iff.mpr
    intro heq
    change (path t : ℂ) = (x : ℂ) + t • v at ht
    rw [heq, eq_comm, add_eq_left] at ht
    exact (smul_ne_zero (ne_of_gt hpos) hv) ht
  have hFline : HasDerivAt (F ∘ line) (D v) 0 := by
    apply HasFDerivAt.comp_hasDerivAt
    · simpa [line] using hF
    · exact hline
  have hderiv : Tendsto (fun t : ℝ => |(F (line t) - F (x : ℂ)) / t|)
      (𝓝[>] 0) (𝓝 |D v|) := by
    have ht := hFline.tendsto_slope.mono_left
      (nhdsWithin_mono (0 : ℝ) (show Ioi 0 ⊆ ({0} : Set ℝ)ᶜ from
        fun t ht => mem_compl_singleton_iff.mpr (ne_of_gt ht)))
    have ht' : Tendsto (fun t : ℝ => (F (line t) - F (x : ℂ)) / t)
        (𝓝[>] 0) (𝓝 (D v)) := by
      convert ht using 1
      funext t
      simp [slope_def_field, line]
    exact (continuous_abs.tendsto (D v)).comp ht'
  have hratio := (tendsto_euclideanDistance_div_hyperbolicDistance x).comp hpath_punctured
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have ht := hratio.mul (hderiv.div_const ‖v‖)
  have hlimit : Tendsto (fun t : ℝ =>
      ENNReal.ofReal (|F (path t : ℂ) - F (x : ℂ)| / dist (path t) x))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (x.im * (|D v| / ‖v‖)))) := by
    apply ((ENNReal.continuous_ofReal.tendsto _).comp ht).congr'
    filter_upwards [hpath_eq',
      self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t hcoe htpos
    have ht0 : 0 < t := htpos
    have hd : dist ((path t : ℍ) : ℂ) (x : ℂ) = t * ‖v‖ := by
      rw [hcoe, dist_eq_norm]
      change ‖(x : ℂ) + t • v - (x : ℂ)‖ = _
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
    change ENNReal.ofReal
      ((dist ((path t : ℍ) : ℂ) (x : ℂ) / dist (path t) x) *
        (|(F (line t) - F (x : ℂ)) / t| / ‖v‖)) = _
    rw [hd, hcoe, abs_div, abs_of_pos ht0]
    congr 1
    field_simp
  apply le_iInf
  intro R
  apply le_of_tendsto hlimit
  have hnear := (hpath.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
    (Metric.ball_mem_nhds x R.property)
  have hne := hpath_punctured.eventually (self_mem_nhdsWithin (a := x) (s := ({x} : Set ℍ)ᶜ))
  filter_upwards [hnear, hne] with t ht htx
  exact le_iSup (fun y : {y : ℍ // y ≠ x ∧ dist y x < R.val} =>
      ENNReal.ofReal (|F (y.val : ℂ) - F (x : ℂ)| / dist y.val x))
    ⟨path t, mem_compl_singleton_iff.mp htx, Metric.mem_ball.mp ht⟩

/-- The intrinsic upper half-plane slope of a differentiable real function
is the Euclidean operator norm of its differential times the height. -/
theorem upperHalfPlane_localSlope_eq_differential {F : ℂ → ℝ} {x : ℍ}
    {D : ℂ →L[ℝ] ℝ} (hF : HasFDerivAt F D (x : ℂ)) :
    localSlope (fun y : ℍ => F (y : ℂ)) x = ENNReal.ofReal (x.im * ‖D‖) := by
  let L := localSlope (fun y : ℍ => F (y : ℂ)) x
  have hub : L ≤ ENNReal.ofReal (x.im * ‖D‖) := upperHalfPlane_localSlope_le_differential hF
  have hfin : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hub
  apply le_antisymm hub
  have hn : ‖D‖ ≤ L.toReal / x.im := by
    apply D.opNorm_le_bound (by positivity)
    intro v
    by_cases hv : v = 0
    · simp [hv]
    have h := directional_slope_bound hF hv
    change ENNReal.ofReal (x.im * (|D v| / ‖v‖)) ≤ L at h
    rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    rw [Real.norm_eq_abs]
    apply (div_le_iff₀ (norm_pos_iff.mpr hv)).mp
    apply (le_div_iff₀ x.im_pos).mpr
    simpa only [mul_comm] using h
  calc
    _ ≤ ENNReal.ofReal (x.im * (L.toReal / x.im)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hn x.im_pos.le)
    _ = L := by rw [mul_div_cancel₀ _ x.im_pos.ne', ENNReal.ofReal_toReal hfin]

private theorem quotient_image_small_ball
    (S : WP.External.HyperbolicPacking.QuotientSurface) {x : ℍ} {r : ℝ}
    (hx : x ∈ S.domain)
    (hisom : WP.External.HyperbolicPacking.IsometryOn S.project (Metric.ball x r))
    (hr : 0 < r) :
    S.project '' Metric.ball x r = Metric.ball (S.project x) r := by
  have hxb : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  apply Subset.antisymm
  · rintro p ⟨z, hz, rfl⟩
    simpa only [Metric.mem_ball, hisom z hz x hxb] using hz
  · intro p hp
    obtain ⟨z, hz, rfl⟩ := S.surjective_on_domain p
    have hdist : dist (S.project x) (S.project z) < r := by
      rwa [dist_comm, ← Metric.mem_ball]
    rw [S.quotient_distance x hx z hz] at hdist
    obtain ⟨_, ⟨δ, rfl⟩, hδ⟩ :=
      exists_lt_of_csInf_lt (Set.range_nonempty _) hdist
    refine ⟨δ.val z, Metric.mem_ball.mpr (by rwa [dist_comm]), ?_⟩
    exact ((S.fibers z hz (δ.val z) (S.invariant δ z hz)).mpr ⟨δ, rfl⟩).symm

/-- The local slope on the original quotient equals that of its lift at an
interior point. The quotient ball uses the intrinsic surface metric. -/
theorem quotient_interior_localSlope_eq
    (S : WP.External.HyperbolicPacking.QuotientSurface) {x : ℍ}
    (hx : x ∈ interior S.domain) (f : S.Point → ℝ) :
    localSlope f (S.project x) = localSlope (f ∘ S.project) x := by
  obtain ⟨ρ, hρ, _, hisom, _⟩ := S.local_area x hx
  have hxρ : x ∈ Metric.ball x ρ := Metric.mem_ball_self hρ
  have image_ball (r : ℝ) (hr : 0 < r) (hrρ : r ≤ ρ) :
      S.project '' Metric.ball x r = Metric.ball (S.project x) r :=
    quotient_image_small_ball S (interior_subset hx)
      (fun z hz y hy => hisom z (Metric.ball_subset_ball hrρ hz)
        y (Metric.ball_subset_ball hrρ hy)) hr
  apply le_antisymm
  · apply le_iInf
    intro R
    let r : ℝ := min R.val ρ
    have hr : 0 < r := lt_min R.property hρ
    refine (iInf_le _ (⟨r, hr⟩ : {r : ℝ // 0 < r})).trans ?_
    apply iSup_le
    rintro ⟨p, hpne, hp⟩
    have hp' : p ∈ S.project '' Metric.ball x r :=
      (image_ball r hr (min_le_right _ _)).symm ▸ Metric.mem_ball.mpr hp
    obtain ⟨z, hz, rfl⟩ := hp'
    have hzR : dist z x < R.val :=
      (Metric.mem_ball.mp hz).trans_le (min_le_left _ _)
    have hzρ : z ∈ Metric.ball x ρ := Metric.ball_subset_ball (min_le_right _ _) hz
    have hzne : z ≠ x := fun h => hpne (congrArg S.project h)
    change ENNReal.ofReal (|f (S.project z) - f (S.project x)| /
      dist (S.project z) (S.project x)) ≤ _
    simpa only [Function.comp_apply, hisom z hzρ x hxρ] using
      (le_iSup (fun y : {y : ℍ // y ≠ x ∧ dist y x < R.val} =>
        ENNReal.ofReal (|(f ∘ S.project) y.val - (f ∘ S.project) x| / dist y.val x))
        ⟨z, hzne, hzR⟩)
  · apply le_iInf
    intro R
    let r : ℝ := min R.val ρ
    have hr : 0 < r := lt_min R.property hρ
    refine (iInf_le _ (⟨r, hr⟩ : {r : ℝ // 0 < r})).trans ?_
    apply iSup_le
    rintro ⟨z, hzne, hz⟩
    have hzρ : z ∈ Metric.ball x ρ :=
      Metric.ball_subset_ball (min_le_right _ _) (Metric.mem_ball.mpr hz)
    have hd := hisom z hzρ x hxρ
    have hpne : S.project z ≠ S.project x := by
      intro h
      rw [h, dist_self] at hd
      exact hzne (dist_eq_zero.mp hd.symm)
    have hpR : dist (S.project z) (S.project x) < R.val :=
      hd ▸ hz.trans_le (min_le_left _ _)
    simpa only [Function.comp_apply, hd] using
      (le_iSup (fun p : {p : S.Point // p ≠ S.project x ∧ dist p (S.project x) < R.val} =>
        ENNReal.ofReal (|f p.val - f (S.project x)| / dist p.val (S.project x)))
        ⟨S.project z, hpne, hpR⟩)

/-- A differentiable extension of the lifted function gives the pointwise
intrinsic slope on the quotient in the original hyperbolic metric. -/
theorem quotient_interior_localSlope_eq_differential
    (S : WP.External.HyperbolicPacking.QuotientSurface) {x : ℍ}
    (hx : x ∈ interior S.domain) (f : S.Point → ℝ) {F : ℂ → ℝ}
    {D : ℂ →L[ℝ] ℝ} (hF : HasFDerivAt F D (x : ℂ))
    (hchart : ∀ᶠ y : ℍ in 𝓝 x, F (y : ℂ) = f (S.project y)) :
    localSlope f (S.project x) = ENNReal.ofReal (x.im * ‖D‖) := by
  have hxF := hchart.self_of_nhds
  rw [quotient_interior_localSlope_eq S hx]
  have hFsmall := upperHalfPlane_localSlope_eq_differential hF
  have hlocal : localSlope (f ∘ S.project) x =
      localSlope (fun y : ℍ => F (y : ℂ)) x := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hchart
    apply le_antisymm
    · apply le_iInf
      intro R
      let s : ℝ := min r R.val
      refine (iInf_le _ (⟨s, lt_min hr R.property⟩ : {s : ℝ // 0 < s})).trans ?_
      apply iSup_le
      rintro ⟨y, hyne, hy⟩
      have hyF : F (y : ℂ) = f (S.project y) :=
        hball (Metric.mem_ball.mpr (hy.trans_le (min_le_left _ _)))
      simp only [Function.comp_apply, ← hyF, ← hxF]
      exact le_iSup (fun z : {z : ℍ // z ≠ x ∧ dist z x < R.val} =>
        ENNReal.ofReal (|F (z.val : ℂ) - F (x : ℂ)| / dist z.val x))
        ⟨y, hyne, hy.trans_le (min_le_right _ _)⟩
    · apply le_iInf
      intro R
      let s : ℝ := min r R.val
      refine (iInf_le _ (⟨s, lt_min hr R.property⟩ : {s : ℝ // 0 < s})).trans ?_
      apply iSup_le
      rintro ⟨y, hyne, hy⟩
      have hyF : F (y : ℂ) = f (S.project y) :=
        hball (Metric.mem_ball.mpr (hy.trans_le (min_le_left _ _)))
      simp only [hyF, hxF]
      exact le_iSup (fun z : {z : ℍ // z ≠ x ∧ dist z x < R.val} =>
        ENNReal.ofReal (|(f ∘ S.project) z.val - (f ∘ S.project) x| / dist z.val x))
        ⟨y, hyne, hy.trans_le (min_le_right _ _)⟩
  exact hlocal ▸ hFsmall

end WP.Spectral.RelativeGeodesic
