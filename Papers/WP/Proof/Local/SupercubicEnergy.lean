import Papers.WP.Proof.Local.SupercubicReference
import Papers.WP.Proof.Geometry.ActualCuspCutoff.OriginalHeatCutoff
import Papers.WP.Proof.Geometry.ActualFilledWeightArea.UpperPlane

/-! Transfer the reference capacitors to the genuine original weak gradient.
The area change and the gradient are estimated in the same complex coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP WP.V5.Spectral.PlanarCutoffs WP.V5.Spectral.FilledWeightArea
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods.Filling
open WP.V5.Task2.CriticalMoving IsManifold
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal UpperHalfPlane MatrixGroups Manifold ContDiff

namespace WP.V5.DenseGeometry.Capacitors
variable {Γ Δ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (e : FilledPoint Γ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ FilledPoint Δ)

/-- Points that also belong to the unfilled reference surface. -/
def overlap : Set (OrbitSurface Γ) :=
  (e ∘ oldPoint Γ) ⁻¹' range (oldPoint Δ)

theorem overlap_open : IsOpen (overlap e) :=
  (oldPoint_isOpenEmbedding Δ).isOpen_range.preimage
    (e.continuous.comp (continuous_oldPoint Γ))

theorem match_old {q : OrbitSurface Γ} (hq : q ∈ overlap e) :
    oldPoint Δ (restrictOld Γ Δ e q) = e (oldPoint Γ q) := by
  obtain ⟨y, hy⟩ := hq
  change oldPoint Δ y = e (oldPoint Γ q) at hy
  simp only [restrictOld, Function.comp_apply, ← hy, oldPartial_symm_oldPoint]

theorem match_injective : InjOn (restrictOld Γ Δ e) (overlap e) := by
  intro x hx y hy he
  exact (oldPoint_isOpenEmbedding Γ).injective
    (e.injective ((match_old e hx).symm.trans ((congrArg (oldPoint Δ) he).trans
      (match_old e hy))))

theorem match_analytic {q : OrbitSurface Γ} (hq : q ∈ overlap e) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (restrictOld Γ Δ e) q := by
  obtain ⟨y, hy⟩ := hq
  exact (unfill_analytic Δ y).comp_of_eq
    ((e.contMDiff.comp (oldPoint_analytic Γ)) q) hy.symm

/-- The zero extension is valid at extra punctures since a trial has compact support. -/
def pull (f : OrbitSurface Δ → ℝ) : OrbitSurface Γ → ℝ :=
  (overlap e).indicator (f ∘ restrictOld Γ Δ e)

theorem pull_support {f : OrbitSurface Δ → ℝ} (hf : HasCompactSupport f) :
    tsupport (pull e f) ⊆ (e ∘ oldPoint Γ) ⁻¹' (oldPoint Δ '' tsupport f) := by
  apply closure_minimal
  · intro x hx
    change pull e f x ≠ 0 at hx
    have hm : x ∈ overlap e := by
      by_contra! h
      exact hx (indicator_of_notMem h _)
    rw [pull, indicator_of_mem hm] at hx
    exact ⟨_, subset_closure (show restrictOld Γ Δ e x ∈ Function.support f from hx),
      match_old e hm⟩
  exact (hf.image (continuous_oldPoint Δ)).isClosed.preimage
    (e.continuous.comp (continuous_oldPoint Γ))

theorem pull_zero_near {f : OrbitSurface Δ → ℝ} (hf : HasCompactSupport f)
    {x : OrbitSurface Γ} (hx : x ∉ overlap e) :
    ∀ᶠ y in 𝓝 x, pull e f y = 0 := by
  have hn : x ∉ tsupport (pull e f) := by
    intro h
    obtain ⟨z, _, hz⟩ := pull_support e hf h
    exact hx ⟨z, hz⟩
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hn] with y hy
  exact by_contra fun h => hy (subset_closure h)

theorem pull_continuous {f : OrbitSurface Δ → ℝ} (hf : HasCompactSupport f)
    (hc : Continuous f) : Continuous (pull e f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ overlap e
  · apply (hc.continuousAt.comp (match_analytic e hx).continuousAt).congr
    filter_upwards [(overlap_open e).mem_nhds hx] with y hy
    exact (indicator_of_mem hy _).symm
  have hz : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x] pull e f :=
    (pull_zero_near e hf hx).mono fun y h => Eq.symm h
  exact continuousAt_const.congr hz

def project (Γ : Subgroup SL(2, ℝ)) (z : ℂ) : OrbitSurface Γ :=
  OrbitSurface.projection Γ (UpperHalfPlane.ofComplex z)

theorem project_meas (Γ : Subgroup SL(2, ℝ)) : Measurable (project Γ) :=
  (OrbitSurface.measurable_projection Γ).comp original_ofComplex_measurable

theorem project_analytic (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    {z : ℂ} (hz : 0 < z.im) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (project Γ) z :=
  ((OrbitSurface.analytic_projection Γ) _).comp _ (UpperHalfPlane.contMDiffAt_ofComplex hz)

private def active : Set ℂ := {z | 0 < z.im ∧ project Γ z ∈ overlap e}

private def toRef : ℂ → OrbitSurface Δ := restrictOld Γ Δ e ∘ project Γ

private theorem coordinates {x : ℂ} (hx : x ∈ active e) :
    ∃ (U : Set ℂ) (g : ℂ → ℂ), IsOpen U ∧ x ∈ U ∧ U ⊆ active e ∧
      ∀ z ∈ U, AnalyticAt ℂ g z ∧ 0 < (g z).im ∧ project Δ (g z) = toRef e z := by
  let p := toRef e x
  let c := chartAt ℂ p
  let g := c ∘ toRef e
  have h (z : ℂ) (hz : z ∈ active e) :
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (toRef e) z :=
    (match_analytic e hz.2).comp _ (project_analytic Γ hz.1)
  let U := active e ∩ toRef e ⁻¹' c.source
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (inter_mem
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz.1.1)
      ((project_analytic Γ hz.1.1).continuousAt.preimage_mem_nhds
        ((overlap_open e).mem_nhds hz.1.2)))
      ((h z hz.1).continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hz.2))
  refine ⟨U, g, ho, ⟨hx, mem_chart_source ℂ p⟩, inter_subset_left, ?_⟩
  intro z hz
  have hm : toRef e z ∈ c.source := hz.2
  have hca := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
    (chart_mem_maximalAtlas p) hm
  refine ⟨(contMDiffAt_iff_contDiffAt.mp (hca.comp z (h z hz.1))).analyticAt, ?_, ?_⟩
  · exact (OrbitSurface.localInverse Δ (OrbitSurface.representative Δ p) (toRef e z)).im_pos
  · let l := OrbitSurface.localInverse Δ (OrbitSurface.representative Δ p)
    change OrbitSurface.projection Δ (UpperHalfPlane.ofComplex (l (toRef e z))) = _
    rw [UpperHalfPlane.ofComplex_apply, ← OrbitSurface.localInverse_symm Δ
      (OrbitSurface.representative Δ p)]
    exact l.left_inv hm.1

private theorem derivative_bound {u : ℝ → ℝ} {g : ℝ → ℂ} {d : ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hg : HasDerivAt g d 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), |u t - u 0| ≤ B * ‖g t - g 0‖) :
    |deriv u 0| ≤ B * ‖d‖ := by
  by_cases hu : DifferentiableAt ℝ u 0
  swap
  · rw [deriv_zero_of_not_differentiableAt hu, abs_zero]
    positivity
  have hh := hg.tendsto_slope_zero.norm.const_mul B
  apply le_of_tendsto_of_tendsto hu.hasDerivAt.tendsto_slope_zero.abs hh
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h] with t ht
  simp only [zero_add, smul_eq_mul, abs_mul, norm_smul, Real.norm_eq_abs]
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

private theorem project_dist {z w : ℂ} {h : ℝ} (hh : 0 < h)
    (hz : h ≤ z.im) (hw : h ≤ w.im)
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] :
    dist (project Δ z) (project Δ w) ≤ 1 / h * dist z w := by
  have hi := (OrbitSurface.dist_projection_le Δ _ _).trans
    (UpperHalfPlane.dist_le_dist_coe_div_sqrt
      (UpperHalfPlane.ofComplex z) (UpperHalfPlane.ofComplex w))
  unfold project
  apply hi.trans
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hh.trans_le hz),
    UpperHalfPlane.ofComplex_apply_of_im_pos (hh.trans_le hw), div_mul_eq_mul_div, one_mul]
  apply div_le_div_of_nonneg_left dist_nonneg hh
  exact Real.le_sqrt_of_sq_le (by
    rw [sq]
    exact mul_le_mul hz hw hh.le (hh.trans_le hz).le)

private theorem local_rule {f b : OrbitSurface Δ → ℝ} (h : Controls b f)
    (hn : ∀ p, 0 ≤ b p) {z : ℂ} (hz : 0 < z.im) :
    ∃ U ∈ 𝓝 z, ∀ y ∈ U, ∀ w ∈ U,
      |f (project Δ y) - f (project Δ w)| ≤
        b (project Δ z) * (2 / z.im) * dist y w := by
  obtain ⟨V, ho, hv, hl⟩ := h (project Δ z)
  refine ⟨{w : ℂ | z.im / 2 < w.im} ∩ project Δ ⁻¹' V,
    inter_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (half_lt_self hz))
      ((project_analytic Δ hz).continuousAt.preimage_mem_nhds (ho.mem_nhds hv)), ?_⟩
  intro y hy w hw
  apply (hl _ hy.2 _ hw.2).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hn _)
  simpa only [one_div, inv_div] using
    project_dist (half_pos hz) (le_of_lt hy.1) (le_of_lt hw.1) Δ

private def atPlane (z : ℂ) : Plane := (z.re, z.im)

private def fromPlane : Plane →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private lemma lift_eq {u : OrbitSurface Γ → ℝ} {p : Plane} (hp : 0 < p.2) :
    originalRealLift Γ u p = u (project Γ (fromPlane p)) := by
  have h : 0 < (fromPlane p).im := hp
  rw [originalRealLift, dite_eq_left hp, project, UpperHalfPlane.ofComplex_apply_of_im_pos h]
  rfl

private lemma crossing {f : OrbitSurface Δ → ℝ} {z : ℂ} {g : ℂ → ℂ}
    (hz : z ∈ active e) (heq : ∀ᶠ w in 𝓝 z, project Δ (g w) = toRef e w) :
    ∀ᶠ p in 𝓝 (atPlane z),
      originalRealLift Γ (pull e f) p = f (project Δ (g (fromPlane p))) := by
  have ha : active e ∈ 𝓝 z := by
    obtain ⟨U, _, ho, hu, hs, _⟩ := coordinates e hz
    exact mem_of_superset (ho.mem_nhds hu) hs
  have ht : Tendsto fromPlane (𝓝 (atPlane z)) (𝓝 z) :=
    (fromPlane.continuous.continuousAt (x := atPlane z))
  filter_upwards [ht.eventually heq, ht.eventually (show ∀ᶠ w in 𝓝 z, w ∈ active e from ha)]
    with p hp hq
  have h' : 0 < p.2 := hq.1
  rw [lift_eq h', pull, indicator_of_mem hq.2, hp]
  rfl

private theorem line_bound {z : ℂ} {g : ℂ → ℂ} {f b : OrbitSurface Δ → ℝ}
    (hb : Controls b f) (hn : ∀ x, 0 ≤ b x)
    (hz : z ∈ active e) (hg : AnalyticAt ℂ g z) (hi : 0 < (g z).im)
    (heq : ∀ᶠ w in 𝓝 z, project Δ (g w) = toRef e w)
    (v : Plane) (hv : ‖fromPlane v‖ = 1) :
    |lineDeriv ℝ (originalRealLift Γ (pull e f)) (atPlane z) v| ≤
      b (project Δ (g z)) * (2 / (g z).im) * ‖deriv g z‖ := by
  let p := atPlane z
  let a (t : ℝ) := p + t • v
  let r (t : ℝ) := z + t • fromPlane v
  have hp : a 0 = p := by simp [a]
  have hr : r 0 = z := by simp [r]
  have hf (t : ℝ) : fromPlane (a t) = r t := by
    rw [show a t = p + t • v from rfl, map_add, map_smul]
    rfl
  have ha : Tendsto a (𝓝 0) (𝓝 p) := by
    simpa only [hp] using (show Continuous a by unfold a; fun_prop).tendsto 0
  have hd : HasDerivAt r (fromPlane v) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const (fromPlane v)).const_add z)
  have hder : HasDerivAt (g ∘ r) (deriv g z * fromPlane v) 0 := by
    apply HasDerivAt.comp (𝕜' := ℂ) 0 _ hd
    rw [hr]
    exact hg.differentiableAt.hasDerivAt
  obtain ⟨U, hU, hl⟩ := local_rule hb hn hi
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), originalRealLift Γ (pull e f) (a t) =
      f (project Δ ((g ∘ r) t)) := by
    filter_upwards [ha.eventually (crossing e hz heq (f := f))] with t ht
    rw [hf] at ht
    exact ht
  have hi' : U ∈ 𝓝 ((g ∘ r) 0) := by rwa [Function.comp_apply, hr]
  rw [← mul_one ‖deriv g z‖, ← hv, ← norm_mul]
  apply derivative_bound (mul_nonneg (hn _) (div_nonneg (by norm_num) hi.le)) hder
  filter_upwards [he, hder.continuousAt.preimage_mem_nhds hi'] with t ht hu
  change |originalRealLift Γ (pull e f) (a t) - originalRealLift Γ (pull e f) (a 0)| ≤ _
  rw [ht, he.self_of_nhds, ← dist_eq_norm]
  exact hl _ hu _ (mem_of_mem_nhds hi')

private lemma lift_zero_near {f : OrbitSurface Δ → ℝ} (hf : HasCompactSupport f)
    {p : Plane} (hp : 0 < p.2) (hx : project Γ (fromPlane p) ∉ overlap e) :
    ∀ᶠ q in 𝓝 p, originalRealLift Γ (pull e f) q = 0 := by
  have h : 0 < (fromPlane p).im := hp
  have hc := (project_analytic Γ h).continuousAt.comp fromPlane.continuous.continuousAt
  filter_upwards [hc.eventually (pull_zero_near e hf hx),
    (isOpen_lt continuous_const continuous_snd).mem_nhds hp] with q hq hq'
  rwa [lift_eq hq']

private lemma lift_locally_lipschitz {E : ℝ} {f b : OrbitSurface Δ → ℝ}
    (ht : Trial (OrbitSurface.area Δ) E f b) {p : Plane} (hp : 0 < p.2) :
    ∃ B, ∃ U ∈ 𝓝 p, LipschitzOnWith B (originalRealLift Γ (pull e f)) U := by
  classical
  by_cases hx : project Γ (fromPlane p) ∈ overlap e
  swap
  · refine ⟨0, _, lift_zero_near e ht.supp hp hx, LipschitzOnWith.of_dist_le_mul ?_⟩
    intro x hx y hy
    change originalRealLift Γ (pull e f) x = 0 at hx
    change originalRealLift Γ (pull e f) y = 0 at hy
    simp [hx, hy]
  let z := fromPlane p
  have hz : z ∈ active e := ⟨hp, hx⟩
  obtain ⟨V, g, ho, hv, _, he⟩ := coordinates e hz
  obtain ⟨hg, hi, _⟩ := he z hv
  have heq : ∀ᶠ w in 𝓝 z, project Δ (g w) = toRef e w :=
    (ho.eventually_mem hv).mono fun w hw => (he w hw).2.2
  have hc : ∀ᶠ q in 𝓝 p, originalRealLift Γ (pull e f) q = f (project Δ (g (fromPlane q))) :=
    crossing e hz heq
  obtain ⟨K, W, hw, hK⟩ := hg.hasStrictDerivAt.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨U, hu, hl⟩ := local_rule ht.ctrl ht.nn hi
  have hl' : (g ∘ fromPlane) ⁻¹' U ∈ 𝓝 p :=
    (hg.continuousAt.comp (f := fromPlane) (x := p)
      fromPlane.continuous.continuousAt).preimage_mem_nhds hu
  have hw' : fromPlane ⁻¹' W ∈ 𝓝 p := fromPlane.continuous.continuousAt.preimage_mem_nhds hw
  let A := b (project Δ (g z)) * (2 / (g z).im)
  have ha : 0 ≤ A := mul_nonneg (ht.nn _) (div_nonneg (by norm_num) hi.le)
  refine ⟨⟨A * (K * ‖fromPlane‖), mul_nonneg ha (by positivity)⟩, _,
    inter_mem (inter_mem hw' hl') hc, LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro x ⟨⟨h₁, h₂⟩, h₃⟩ y ⟨⟨k₁, k₂⟩, k₃⟩
  rw [h₃, k₃, Real.dist_eq]
  apply (hl _ h₂ _ k₂).trans
  change A * _ ≤ A * (K * ‖fromPlane‖) * dist x y
  rw [mul_assoc A, mul_assoc (K : ℝ)]
  apply mul_le_mul_of_nonneg_left _ ha
  exact (hK.dist_le_mul _ h₁ _ k₁).trans (mul_le_mul_of_nonneg_left
    (fromPlane.lipschitzWith.dist_le_mul x y) K.2)

/-- Original weak gradient with the two literal line derivatives in local lifts. -/
theorem pull_weak_gradient {E : ℝ} {f b : OrbitSurface Δ → ℝ}
    (ht : Trial (OrbitSurface.area Δ) E f b) :
    let g := originalRealLift Γ (pull e f)
    IsWeakGradient Γ (fun q => (pull e f q : ℂ))
      (fun p => ((lineDeriv ℝ g p (1, 0) : ℝ) : ℂ))
      (fun p => ((lineDeriv ℝ g p (0, 1) : ℝ) : ℂ)) := by
  have hEq : planeLift Γ (fun q => (pull e f q : ℂ)) =
      fun p => (originalRealLift Γ (pull e f) p : ℂ) := by
    funext p
    unfold planeLift ActualPDE.zeroExtendedLift originalRealLift
    by_cases h : 0 < p.2 <;> simp [h]
  dsimp only
  unfold IsWeakGradient
  rw [hEq]
  apply weakGradientOn_of_compact_neighborhood
  intro S hS hs
  have ho : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  obtain ⟨K, hK, hsk, hk⟩ := exists_compact_between hS ho hs
  have hl : LocallyLipschitzOn K (originalRealLift Γ (pull e f)) := by
    intro p hp
    obtain ⟨B, U, hu, hB⟩ := lift_locally_lipschitz e ht (hk hp)
    exact ⟨B, U, mem_nhdsWithin_of_mem_nhds hu, hB⟩
  obtain ⟨B, hB⟩ := hl.exists_lipschitzOnWith_of_compact hK
  exact ⟨interior K, isOpen_interior, hsk,
    weakGradientOn_real_lipschitz isOpen_interior (hB.mono interior_subset)⟩

private def density (u : Plane → ℝ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal ((lineDeriv ℝ u (atPlane z) (1, 0))^2 +
    (lineDeriv ℝ u (atPlane z) (0, 1))^2)

private def refDensity (b : OrbitSurface Δ → ℝ) (w : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / w.im ^ 2) * ENNReal.ofReal ((b (project Δ w))^2)

private theorem density_bound {z : ℂ} {g : ℂ → ℂ} {f b : OrbitSurface Δ → ℝ}
    (hb : Controls b f) (hn : ∀ x, 0 ≤ b x)
    (hz : z ∈ active e) (hg : AnalyticAt ℂ g z) (hi : 0 < (g z).im)
    (heq : ∀ᶠ w in 𝓝 z, project Δ (g w) = toRef e w) :
    density (originalRealLift Γ (pull e f)) z ≤
      8 * (ENNReal.ofReal (‖deriv g z‖^2) * refDensity b (g z)) := by
  let M := b (project Δ (g z)) * (2 / (g z).im) * ‖deriv g z‖
  have hm : 0 ≤ M :=
    mul_nonneg (mul_nonneg (hn _) (div_nonneg (by norm_num) hi.le)) (norm_nonneg _)
  have h (v : Plane) (hv : ‖fromPlane v‖ = 1) :
      (lineDeriv ℝ (originalRealLift Γ (pull e f)) (atPlane z) v)^2 ≤ M^2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hm).mpr (line_bound e hb hn hz hg hi heq v hv)
  have h1 := h (1, 0) (by change ‖(1 : ℂ)‖ = 1; simp)
  have h2 := h (0, 1) (by change ‖Complex.I‖ = 1; simp)
  apply (ENNReal.ofReal_le_ofReal (add_le_add h1 h2)).trans_eq
  unfold refDensity M
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (g z).im^2),
    ← ENNReal.ofReal_mul (sq_nonneg _),
    show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

private theorem density_zero {z : ℂ} {f : OrbitSurface Δ → ℝ}
    (hf : HasCompactSupport f) (hz : 0 < z.im) (hx : z ∉ active e) :
    density (originalRealLift Γ (pull e f)) z = 0 := by
  have h := lift_zero_near e hf (p := atPlane z) hz (fun h => hx ⟨hz, h⟩)
  have hd (v : Plane) : lineDeriv ℝ (originalRealLift Γ (pull e f)) (atPlane z) v = 0 := by
    let a (t : ℝ) := atPlane z + t • v
    have h0 : a 0 = atPlane z := by simp [a]
    have hc : Tendsto a (𝓝 0) (𝓝 (atPlane z)) := by
      rw [← h0]
      exact (show Continuous a by unfold a; fun_prop).tendsto _
    change deriv (fun t => originalRealLift Γ (pull e f) (a t)) 0 = 0
    exact ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (hc.eventually h)).deriv
  simp [density, hd]

private def fundamental (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] : Set ℂ :=
  UpperHalfPlane.coe '' OrbitSurface.fundamentalDomain Γ

private theorem fundamental_meas (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] : MeasurableSet (fundamental Γ) :=
  UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr
    (OrbitSurface.measurable_fundamentalDomain Γ)

private theorem fundamental_pos {z : ℂ} (hz : z ∈ fundamental Γ) : 0 < z.im := by
  obtain ⟨p, _, rfl⟩ := hz
  exact p.im_pos

private theorem fundamental_inj : InjOn (project Γ) (fundamental Γ) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
  rw [project, project, UpperHalfPlane.ofComplex_apply, UpperHalfPlane.ofComplex_apply] at he
  exact congrArg UpperHalfPlane.coe (OrbitSurface.injOn_fundamentalDomain Γ hx hy he)

private theorem gradient_as_plane (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (u : Plane → ℝ) :
    gradientEnergy Γ
      (fun p => ((lineDeriv ℝ u p (1, 0) : ℝ) : ℂ))
      (fun p => ((lineDeriv ℝ u p (0, 1) : ℝ) : ℂ)) =
      ∫⁻ z in fundamental Γ, density u z := by
  let B (z : ℂ) := ENNReal.ofReal (1 / z.im ^ 2)
  let h (z : ℂ) := ENNReal.ofReal (z.im^2) * density u z
  have hMP : MeasurePreserving UpperHalfPlane.coe (volume : Measure ℍ)
      (((volume : Measure ℂ).withDensity B).restrict {z : ℂ | 0 < z.im}) :=
    ⟨UpperHalfPlane.measurable_coe, original_upperplane_area_map⟩
  have he := hMP.setLIntegral_comp_emb UpperHalfPlane.measurableEmbedding_coe h
    (OrbitSurface.fundamentalDomain Γ)
  have hm := fundamental_meas Γ
  have hs : fundamental Γ ⊆ {z : ℂ | 0 < z.im} := fun _ hz => fundamental_pos hz
  have hb : Measurable B := by unfold B; fun_prop
  change _ = ∫⁻ z in fundamental Γ, h z ∂(((volume : Measure ℂ).withDensity B).restrict
    {z : ℂ | 0 < z.im}) at he
  rw [Measure.restrict_restrict hm, inter_eq_left.mpr hs,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _ hb _ hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at he
  simp only [gradientEnergy, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [show (fun z : ℍ => ENNReal.ofReal (z.im^2 *
      ((lineDeriv ℝ u (z.re, z.im) (1, 0))^2 + (lineDeriv ℝ u (z.re, z.im) (0, 1))^2))) =
      (fun z : ℍ => h (z : ℂ)) by
      funext z
      rw [ENNReal.ofReal_mul (sq_nonneg _)]
      rfl, he]
  apply setLIntegral_congr_fun hm
  intro z hz
  change B z * h z = _
  unfold B h
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div,
    inv_mul_cancel₀ (pow_ne_zero _ (fundamental_pos hz).ne'), ENNReal.ofReal_one, one_mul]

private lemma analytic_area {S : Set ℂ} (hS : MeasurableSet S)
    (g : ℂ → ℂ) (hg : ∀ z ∈ S, AnalyticAt ℂ g z) (hi : InjOn g S)
    (F : ℂ → ℝ≥0∞) :
    (∫⁻ w in g '' S, F w) =
      ∫⁻ z in S, ENNReal.ofReal (‖deriv g z‖^2) * F (g z) := by
  let D (z : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ
  have hD (z : ℂ) (hz : z ∈ S) : HasFDerivWithinAt g (D z) S z :=
    ((hg z hz).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hd (z : ℂ) : (D z).det = ‖deriv g z‖ ^ 2 := by
    simp [D, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
      Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hD hi F]
  apply setLIntegral_congr_fun hS
  intro z _
  dsimp only
  rw [hd, abs_of_nonneg (sq_nonneg _)]

private lemma quotient_cost {S : Set ℂ} (hS : MeasurableSet S) (hp : ∀ z ∈ S, 0 < z.im)
    (hi : InjOn (project Δ) S) {b : OrbitSurface Δ → ℝ} (hb : Measurable b) :
    (∫⁻ z in S, refDensity b z) =
      ∫⁻ p in project Δ '' S, ENNReal.ofReal ((b p)^2) ∂OrbitSurface.area Δ := by
  let U := UpperHalfPlane.coe ⁻¹' S
  have hU : MeasurableSet U := UpperHalfPlane.measurable_coe hS
  have hm : UpperHalfPlane.coe '' U = S := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      exact ⟨⟨z, hp z hz⟩, hz, rfl⟩
  have he (x : ℍ) : project Δ x = OrbitSurface.projection Δ x := by
    rw [project, UpperHalfPlane.ofComplex_apply]
  have hi' : InjOn (OrbitSurface.projection Δ) U := by
    intro x hx y hy h
    apply UpperHalfPlane.coe_injective
    exact hi hx hy (by rw [he, he, h])
  have him : project Δ '' S = OrbitSurface.projection Δ '' U := by
    rw [← hm, image_image]
    exact image_congr (fun z _ => he z)
  rw [him]
  have hmp := OrbitSurface.measurePreserving_projection_area_restrict Δ hU hi'
  have hL := original_upperplane_set_lintegral U hU
    (fun z => ENNReal.ofReal ((b (project Δ z))^2))
    (((hb.comp (project_meas Δ)).pow_const 2).ennreal_ofReal)
  rw [hm] at hL
  unfold refDensity
  rw [← hL, ← hmp.map_eq, lintegral_map ((hb.pow_const 2).ennreal_ofReal) hmp.measurable]
  simp only [he]

private lemma reference_inj : InjOn (toRef e) (fundamental Γ ∩ active e) := by
  intro x hx y hy he
  exact fundamental_inj hx.1 hy.1 (match_injective e hx.2.2 hy.2.2 he)

private theorem window_energy {E : ℝ} {f b : OrbitSurface Δ → ℝ}
    (ht : Trial (OrbitSurface.area Δ) E f b) {U S : Set ℂ} {g : ℂ → ℂ}
    (ho : IsOpen U) (hu : U ⊆ active e)
    (he : ∀ z ∈ U, AnalyticAt ℂ g z ∧ 0 < (g z).im ∧ project Δ (g z) = toRef e z)
    (hS : MeasurableSet S) (hs : S ⊆ fundamental Γ ∩ U) :
    (∫⁻ z in S, density (originalRealLift Γ (pull e f)) z) ≤
      8 * ∫⁻ p in toRef e '' S, ENNReal.ofReal ((b p)^2) ∂OrbitSurface.area Δ := by
  have hm (z : ℂ) (hz : z ∈ S) := he z (hs hz).2
  have hsub : S ⊆ fundamental Γ ∩ active e := fun _ hz => ⟨(hs hz).1, hu (hs hz).2⟩
  have hinj : InjOn (project Δ ∘ g) S := by
    intro x hx y hy h
    apply reference_inj e (hsub hx) (hsub hy)
    exact (hm x hx).2.2.symm.trans (h.trans (hm y hy).2.2)
  have hg : InjOn g S := fun _ hx _ hy h => hinj hx hy (congrArg (project Δ) h)
  have hc : ContinuousOn g S := fun z hz => (hm z hz).1.continuousAt.continuousWithinAt
  have hi : InjOn (project Δ) (g '' S) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    exact congrArg g (hinj hx hy h)
  have hp : ∀ w ∈ g '' S, 0 < w.im := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hm z hz).2.1
  have him : toRef e '' S = project Δ '' (g '' S) := by
    rw [image_image]
    exact image_congr fun z hz => (hm z hz).2.2.symm
  rw [him, ← quotient_cost (hS.image_of_continuousOn_injOn hc hg) hp hi ht.meas,
    analytic_area hS g (fun z hz => (hm z hz).1) hg,
    ← lintegral_const_mul' _ _ (by norm_num)]
  apply setLIntegral_mono' hS
  intro z hz
  exact density_bound e ht.ctrl ht.nn (hsub hz).2 (hm z hz).1 (hm z hz).2.1
    ((ho.eventually_mem (hs hz).2).mono fun w hw => (he w hw).2.2)

private theorem countable_windows :
    ∃ (U : ℕ → Set ℂ) (g : ℕ → ℂ → ℂ), active e = ⋃ i, U i ∧
      ∀ i, IsOpen (U i) ∧ U i ⊆ active e ∧
        ∀ z ∈ U i, AnalyticAt ℂ (g i) z ∧ 0 < (g i z).im ∧
          project Δ (g i z) = toRef e z := by
  classical
  by_cases ha : (active e).Nonempty
  swap
  · refine ⟨fun _ => ∅, fun _ => 0, ?_, fun i => ⟨isOpen_empty, empty_subset _, ?_⟩⟩
    · simp [not_nonempty_iff_eq_empty.mp ha]
    exact fun _ h => h.elim
  let _ : Nonempty (active e) := ha.to_subtype
  choose V g ho hv hs he using fun x : active e => coordinates e x.property
  obtain ⟨c, hc⟩ := isLindelof_univ.indexed_countable_subcover
    (fun x : active e => (Subtype.val : active e → ℂ) ⁻¹' V x)
    (fun x => (ho x).preimage continuous_subtype_val)
    (fun x _ => mem_iUnion.mpr ⟨x, hv x⟩)
  refine ⟨V ∘ c, g ∘ c, ?_, fun i => ⟨ho (c i), hs (c i), he (c i)⟩⟩
  apply subset_antisymm _ (iUnion_subset fun i => hs (c i))
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc (mem_univ (⟨x, hx⟩ : active e)))
  exact mem_iUnion.mpr ⟨i, hi⟩

/-- Uniform loss independent of the number of trials and both surfaces.
The reference area is integrated only over disjoint image sets. -/
theorem pull_gradient_cost {E : ℝ} {f b : OrbitSurface Δ → ℝ}
    (ht : Trial (OrbitSurface.area Δ) E f b) :
    let g := originalRealLift Γ (pull e f)
    gradientEnergy Γ
      (fun p => ((lineDeriv ℝ g p (1, 0) : ℝ) : ℂ))
      (fun p => ((lineDeriv ℝ g p (0, 1) : ℝ) : ℂ)) ≤ ENNReal.ofReal (8 * E) := by
  classical
  dsimp only
  rw [gradient_as_plane]
  let F := density (originalRealLift Γ (pull e f))
  let B (p : OrbitSurface Δ) := ENNReal.ofReal ((b p)^2)
  obtain ⟨U, g, he, hw⟩ := countable_windows e
  have ha : MeasurableSet (active e) := by
    rw [he]
    exact (isOpen_iUnion fun i => (hw i).1).measurableSet
  let S (i : ℕ) := fundamental Γ ∩ disjointed U i
  have hS (i) : MeasurableSet (S i) := (fundamental_meas Γ).inter
    (MeasurableSet.disjointed (fun i => (hw i).1.measurableSet) i)
  have hs (i) : S i ⊆ fundamental Γ ∩ U i :=
    inter_subset_inter_right _ (disjointed_subset U i)
  have hx (i) : S i ⊆ fundamental Γ ∩ active e :=
    (hs i).trans (inter_subset_inter_right _ (hw i).2.1)
  have hd : Pairwise (Function.onFun Disjoint S) :=
    fun _ _ hij => (disjoint_disjointed U hij).mono inter_subset_right inter_subset_right
  have hall : fundamental Γ ∩ active e = ⋃ i, S i := by
    rw [he, ← iUnion_disjointed (f := U), inter_iUnion]
  let T (i : ℕ) := toRef e '' S i
  have hT (i) : MeasurableSet (T i) := by
    apply (hS i).image_of_continuousOn_injOn _ ((reference_inj e).mono (hx i))
    intro z hz
    have h := (hx i hz).2
    exact ((match_analytic e h.2).comp z (project_analytic Γ h.1)).continuousAt.continuousWithinAt
  have hd' : Pairwise (Function.onFun Disjoint T) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, h, rfl⟩ ⟨y, h', heq⟩
    have hxy := reference_inj e (hx j h') (hx i h) heq
    exact Set.disjoint_left.mp (hd hij) h (hxy ▸ h')
  have hzero : (∫⁻ z in fundamental Γ \ active e, F z) = 0 := by
    apply setLIntegral_eq_zero ((fundamental_meas Γ).diff ha)
    exact fun z hz => density_zero e ht.supp (fundamental_pos hz.1) hz.2
  change (∫⁻ z in fundamental Γ, F z) ≤ _
  rw [← lintegral_inter_add_sdiff _ _ ha, hzero, add_zero, hall, lintegral_iUnion hS hd]
  calc
    _ ≤ ∑' i, 8 * ∫⁻ p in T i, B p ∂OrbitSurface.area Δ :=
        ENNReal.tsum_le_tsum fun i =>
          window_energy e ht (hw i).1 (hw i).2.1 (hw i).2.2 (hS i) (hs i)
    _ = 8 * ∫⁻ p in ⋃ i, T i, B p ∂OrbitSurface.area Δ := by
        rw [lintegral_iUnion hT hd', ENNReal.tsum_mul_left]
    _ ≤ 8 * ENNReal.ofReal E :=
        mul_le_mul' le_rfl ((setLIntegral_le_lintegral _ _).trans ht.cost)
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num

end WP.V5.DenseGeometry.Capacitors
end
