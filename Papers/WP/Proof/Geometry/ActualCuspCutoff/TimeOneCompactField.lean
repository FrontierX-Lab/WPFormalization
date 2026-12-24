import Papers.WP.Proof.Geometry.HyperbolicCutoffSmoothing.QuotientRadialEnergy

/-! Compactly truncated radial profiles. The affine differentiation argument
is parameterized from QuotientRadialEnergy to permit growing support radii. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped UpperHalfPlane MatrixGroups Topology ContDiff
namespace WP.V5.Spectral.PlanarCutoffs.TimeOne.Compact
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.CutoffSmoothing
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.OriginalWeakForm

structure RadialWindow where
  shape : ℝ → ℝ
  radius : ℝ
  positive : 0 < radius
  smooth : ContDiffOn ℝ ∞ shape (Ici 1)
  vanishes : ∀ x, Real.cosh radius ≤ x → shape x = 0

variable (ρ : RadialWindow)

def pointKernel (z w : ℍ) : ℝ := ρ.shape (Real.cosh (dist z w))

def planeKernel (z w : ℂ) : ℝ := ρ.shape (radialPhase z w)

theorem point_eq_plane (z w : ℍ) :
    pointKernel ρ z w = planeKernel ρ (z : ℂ) w := by
  rw [planeKernel,radialPhase_eq_cosh,pointKernel]

theorem plane_smooth : ContDiffOn ℝ ∞
    (fun p : ℂ × ℂ => planeKernel ρ p.1 p.2) (upper ×ˢ upper) := by
  refine ρ.smooth.comp radialPhase_smooth ?_
  intro x hx
  let z : ℍ := ⟨x.1,hx.1⟩
  let w : ℍ := ⟨x.2,hx.2⟩
  change 1 ≤ radialPhase (z : ℂ) w
  rw [radialPhase_eq_cosh]
  exact Real.one_le_cosh _

theorem point_support (p : ℍ) : tsupport (pointKernel ρ p) ⊆ closedBall p ρ.radius := by
  refine closure_minimal ?_ isClosed_closedBall
  intro w hw
  change dist w p ≤ ρ.radius
  by_contra! h
  apply hw
  refine ρ.vanishes _ ?_
  rw [Real.cosh_le_cosh, abs_of_nonneg ρ.positive.le, abs_of_nonneg dist_nonneg, dist_comm]
  exact h.le

def fieldAverage (g : ℍ → ℝ) (p : ℍ) : ℝ := ∫ w, pointKernel ρ p w * g w

def weight (p w : Plane) : ℝ :=
  if 0 < w.2 then (planeKernel ρ) (toComplexPlane p) (toComplexPlane w) / w.2 ^ 2 else 0

theorem weight_actual (p w : ℍ) :
    (weight ρ) (planeCoordinates p) (planeCoordinates w) = (pointKernel ρ) p w / w.im ^ 2 := by
  rw [weight, ite_eq_left (show 0 < (planeCoordinates w).2 from w.im_pos),
    (point_eq_plane ρ)]
  rfl

theorem weight_smooth :
    ContDiffOn ℝ ∞ (fun x : Plane × Plane => (weight ρ) x.1 x.2)
      (upperPlane ×ˢ upperPlane) := by
  have h := (plane_smooth ρ).comp
    ((toComplexPlane.contDiff.comp contDiff_fst).prodMk
      (toComplexPlane.contDiff.comp contDiff_snd)).contDiffOn
    (show MapsTo (fun x : Plane × Plane => (toComplexPlane x.1, toComplexPlane x.2))
      (upperPlane ×ˢ upperPlane) (upper ×ˢ upper) from fun _ hx => ⟨hx.1, hx.2⟩)
  have hd : ContDiff ℝ ∞ (fun x : Plane × Plane => x.2.2 ^ 2) :=
    (contDiff_snd.comp contDiff_snd).pow 2
  refine (h.div hd.contDiffOn (fun x hx => pow_ne_zero _ (ne_of_gt hx.2))).congr ?_
  intro x hx
  rw [weight, ite_eq_left (show 0 < x.2.2 from hx.2)]
  rfl

theorem weight_support (z : ℍ) :
    tsupport ((weight ρ) (planeCoordinates z)) ⊆ coordWindow z ρ.radius := by
  refine closure_minimal ?_ (coordWindow_compact _ _).isClosed
  intro w hw
  have hu : 0 < w.2 := by
    by_contra h
    exact hw (by rw [weight, ite_eq_right h])
  let v : ℍ := ⟨toComplexPlane w, hu⟩
  refine ⟨v, (point_support ρ) z (subset_tsupport _ ?_), rfl⟩
  intro hv
  apply hw
  change (weight ρ) (planeCoordinates z) (planeCoordinates v) = _
  rw [(weight_actual ρ), hv, zero_div]

theorem weight_test (z : ℍ) :
    ContDiff ℝ ∞ ((weight ρ) (planeCoordinates z)) ∧
    HasCompactSupport ((weight ρ) (planeCoordinates z)) ∧
    tsupport ((weight ρ) (planeCoordinates z)) ⊆ upperPlane := by
  have hs := (weight_support ρ) z
  have hu := hs.trans (coordWindow_upper z _)
  refine ⟨?_, (coordWindow_compact z _).of_isClosed_subset (isClosed_tsupport _) hs, hu⟩
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w ∈ upperPlane
  · have h := (weight_smooth ρ).comp
      ((contDiff_const (c := planeCoordinates z)).prodMk contDiff_id).contDiffOn
      (show MapsTo (fun w : Plane => (planeCoordinates z, w)) upperPlane
        (upperPlane ×ˢ upperPlane) from fun _ hx => ⟨z.im_pos, hx⟩)
    exact (h w hw).contDiffAt ((isOpen_lt continuous_const continuous_snd).mem_nhds hw)
  · have h : w ∉ tsupport ((weight ρ) (planeCoordinates z)) := mt (@hu w) hw
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)

private lemma affinePhase (a b t : ℝ) (ht : 0 < 1 + t * b) (p w : Plane) :
    radialPhase (toComplexPlane (affinePath a b p t))
      (toComplexPlane (affinePath a b w t)) =
    radialPhase (toComplexPlane p) (toComplexPlane w) := by
  change 1 + ((p.1 + t * (a + b * p.1) - (w.1 + t * (a + b * w.1))) ^ 2 +
    (p.2 + t * (b * p.2) - (w.2 + t * (b * w.2))) ^ 2) /
    (2 * (p.2 + t * (b * p.2)) * (w.2 + t * (b * w.2))) =
      1 + ((p.1 - w.1) ^ 2 + (p.2 - w.2) ^ 2) / (2 * p.2 * w.2)
  have h (x y c : ℝ) : x + t * (c + b * x) - (y + t * (c + b * y)) =
      (1 + t * b) * (x - y) := by ring
  rw [h p.1 w.1 a, show p.2 + t * (b * p.2) - (w.2 + t * (b * w.2)) =
    (1 + t * b) * (p.2 - w.2) by ring,
    show 2 * (p.2 + t * (b * p.2)) * (w.2 + t * (b * w.2)) =
      (1 + t * b) ^ 2 * (2 * p.2 * w.2) by ring,
    mul_pow, mul_pow, ← mul_add, mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')]

theorem weight_affine (a b t : ℝ) (ht : 0 < 1 + t * b) (p w : Plane) (hw : w ∈ upperPlane) :
    (1 + t * b) ^ 2 * (weight ρ) (affinePath a b p t) (affinePath a b w t) =
      (weight ρ) p w := by
  have he : (affinePath a b w t).2 = (1 + t * b) * w.2 := by
    change w.2 + t * (b * w.2) = _
    ring
  rw [weight, he, ite_eq_left (mul_pos ht hw), weight, ite_eq_left (show 0 < w.2 from hw),
    planeKernel, planeKernel, affinePhase a b t ht, mul_pow]
  field_simp

def dWeight (p w : Plane) :=
  fderiv ℝ (fun x : Plane × Plane => (weight ρ) x.1 x.2) (p, w)

theorem weight_deriv (p w : Plane) (hp : p ∈ upperPlane) (hw : w ∈ upperPlane) :
    HasFDerivAt (fun x : Plane × Plane => (weight ρ) x.1 x.2)
      ((dWeight ρ) p w) (p, w) := by
  have ho : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  exact (((weight_smooth ρ) _ ⟨hp, hw⟩).contDiffAt
    ((ho.prod ho).mem_nhds ⟨hp, hw⟩)).differentiableAt (by simp) |>.hasFDerivAt

theorem weight_along_field (a b : ℝ) (p w : Plane) (hp : p ∈ upperPlane)
    (hw : w ∈ upperPlane) :
    2 * b * (weight ρ) p w +
      (dWeight ρ) p w (affineField a b p, affineField a b w) = 0 := by
  have hpath := (affinePath_deriv a b p).prodMk (affinePath_deriv a b w)
  have hd := ((weight_deriv ρ) p w hp hw).comp_hasDerivAt_of_eq (0 : ℝ)
    hpath (by simp [affinePath])
  have hsc : HasDerivAt (fun t : ℝ => (1 + t * b) ^ 2) (2 * b) 0 := by
    simpa using! ((((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add 1).pow 2)
  have he : (fun t : ℝ => (1 + t * b) ^ 2 *
      (weight ρ) (affinePath a b p t) (affinePath a b w t)) =ᶠ[𝓝 0]
        (fun _ => (weight ρ) p w) := by
    have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t * b :=
      (isOpen_lt continuous_const (continuous_const.add
        (continuous_id.mul continuous_const))).mem_nhds (by simp)
    exact hpos.mono fun t ht => (weight_affine ρ) a b t ht p w hw
  have hzero := (hasDerivAt_const (0 : ℝ) ((weight ρ) p w)).congr_of_eventuallyEq he
  have h := (hsc.mul hd).unique hzero
  simpa [Function.comp_apply, affinePath] using h

def weightX (a b : ℝ) (p w : Plane) := (a + b * w.1) * weight ρ p w

def weightY (b : ℝ) (p w : Plane) := (b * w.2) * weight ρ p w

theorem weight_divergence (a b : ℝ) (p w : Plane) (hp : p ∈ upperPlane)
    (hw : w ∈ upperPlane) :
    (dWeight ρ) p w (affineField a b p, 0) =
      -(testX ((weightX ρ) a b p) w + testY ((weightY ρ) b p) w) := by
  let D := (dWeight ρ) p w
  have hw' : HasFDerivAt ((weight ρ) p) (D.comp (ContinuousLinearMap.inr ℝ Plane Plane)) w := by
    have hl : HasFDerivAt (fun x : Plane => (p, x)) (ContinuousLinearMap.inr ℝ Plane Plane) w := by
      simpa only [id_eq, ContinuousLinearMap.inr] using
        (hasFDerivAt_const p w).prodMk (hasFDerivAt_id w)
    exact ((weight_deriv ρ) p w hp hw).comp w hl
  have hx := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := w)).const_mul b).const_add a
  have hy := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := w)).const_mul b
  have hs : (affineField a b p, affineField a b w) =
      (affineField a b p, (0 : Plane)) + (a + b * w.1) • ((0 : Plane), ((1, 0) : Plane)) +
        (b * w.2) • ((0 : Plane), ((0, 1) : Plane)) := by
    simp [affineField, Prod.smul_mk, Prod.mk_add_mk]
  have h := (weight_along_field ρ) a b p w hp hw
  rw [hs, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  unfold testX testY weightX weightY
  erw [(hx.mul hw').fderiv, (hy.mul hw').fderiv]
  change D (affineField a b p, 0) =
    -((a + b * w.1) * D (0, (1, 0)) + (weight ρ) p w * (b * 1) +
      (b * w.2 * D (0, (0, 1)) + (weight ρ) p w * (b * 1)))
  unfold D
  linarith

def weightedMean (g : Plane → ℝ) (p : Plane) := ∫ w, g w * weight ρ p w

theorem weightedMean_actual {g : Plane → ℝ} (hg : LocallyIntegrableOn g upperPlane volume)
    (p : ℍ) : (weightedMean ρ) g (planeCoordinates p) =
      (fieldAverage ρ) (g ∘ planeCoordinates) p := by
  let F (w : Plane) := g w * (weight ρ) (planeCoordinates p) w
  have hF : AEStronglyMeasurable (fun x => (F x : ℂ)) (volume.restrict upperPlane) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hg.aestronglyMeasurable.mul ((weight_test ρ) p).1.continuous.aestronglyMeasurable)
  have hs (x : Plane) (hx : x ∉ upperPlane) : (F x : ℂ) = 0 := by
    simp [F, weight, show ¬0 < x.2 from hx]
  have h := integral_weighted_planeCoordinates hF hs
  have he (w : ℍ) : w.im ^ 2 • (F (planeCoordinates w) : ℂ) =
      (((pointKernel ρ) p w * g (planeCoordinates w) : ℝ) : ℂ) := by
    rw [Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    unfold F
    rw [(weight_actual ρ)]
    have := w.im_pos
    field_simp
  simp_rw [he, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h.symm

theorem weightedMean_local (g : Plane → ℝ) (z : ℍ) :
    (weightedMean ρ) g =ᶠ[𝓝 (planeCoordinates z)]
      (fun p => ∫ w in coordWindow z (ρ.radius + 1), g w • (weight ρ) p w) := by
  have ho := planeCoordinates_open (ball z 1) isOpen_ball
  filter_upwards [ho.mem_nhds (mem_image_of_mem _ (mem_ball_self (by norm_num)))]
  rintro _ ⟨p, hp, rfl⟩
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro w hw
  have hn : w ∉ tsupport ((weight ρ) (planeCoordinates p)) := by
    intro h
    obtain ⟨v, hv, rfl⟩ := (weight_support ρ) p h
    apply hw
    refine ⟨v, mem_closedBall.mpr ?_, rfl⟩
    linarith [mem_closedBall.mp hv, mem_ball.mp hp, dist_triangle v p z]
  rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]

theorem weightedMean_derivative {g : Plane → ℝ}
    (hg : LocallyIntegrableOn g upperPlane volume) (p : ℍ) :
    HasFDerivAt ((weightedMean ρ) g)
      (∫ w in coordWindow p (ρ.radius + 1), g w •
        ((dWeight ρ) (planeCoordinates p) w).comp leftInsert) (planeCoordinates p) := by
  have hk := coordWindow_compact p (ρ.radius + 1)
  have hu := coordWindow_upper p (ρ.radius + 1)
  have h := hasFDerivAt_integrable_chart_parameter upperPlane_open upperPlane_open hk hu
    g (hg.integrableOn_compact_subset hu hk) _ (weight_smooth ρ) (planeCoordinates p) p.im_pos
  exact h.congr_of_eventuallyEq ((weightedMean_local ρ) g p)

theorem weightedMean_smooth {g : Plane → ℝ} (hg : LocallyIntegrableOn g upperPlane volume) :
    ContDiffOn ℝ ∞ ((weightedMean ρ) g) upperPlane := by
  intro x hx
  obtain ⟨p, rfl⟩ := show x ∈ range planeCoordinates by rwa [range_planeCoordinates]
  have hk := coordWindow_compact p (ρ.radius + 1)
  have hu := coordWindow_upper p (ρ.radius + 1)
  have h := contDiffOn_integrable_chart_parameter upperPlane_open upperPlane_open hk hu
    g (hg.integrableOn_compact_subset hu hk) _ (weight_smooth ρ)
  have hC := (h _ hx).contDiffAt (upperPlane_open.mem_nhds hx)
  exact (hC.congr_of_eventuallyEq ((weightedMean_local ρ) g p)).contDiffWithinAt

theorem weightedMean_deriv_apply {g : Plane → ℝ} (hg : LocallyIntegrableOn g upperPlane volume)
    (p : ℍ) (v : Plane) :
    fderiv ℝ ((weightedMean ρ) g) (planeCoordinates p) v =
      ∫ w in coordWindow p (ρ.radius + 1), g w *
        (dWeight ρ) (planeCoordinates p) w (v, 0) := by
  have hu := coordWindow_upper p (ρ.radius + 1)
  have hk := coordWindow_compact p (ρ.radius + 1)
  have hd := (weight_smooth ρ).continuousOn_fderiv_of_isOpen
    (upperPlane_open.prod upperPlane_open) (by simp)
  have hc : ContinuousOn (fun w => ((dWeight ρ) (planeCoordinates p) w).comp leftInsert)
      (coordWindow p (ρ.radius + 1)) :=
    (hd.comp ((continuous_const (y := planeCoordinates p)).prodMk continuous_id).continuousOn
      (fun w hw => ⟨p.im_pos, hu hw⟩)).clm_comp continuousOn_const
  have hi := (hg.integrableOn_compact_subset hu hk).smul_continuousOn hc hk
  rw [((weightedMean_derivative ρ) hg p).fderiv, ContinuousLinearMap.integral_apply hi]
  rfl

theorem weight_affine_tests (a b : ℝ) (p : ℍ) :
    let P := planeCoordinates p
    let Q := coordWindow p (ρ.radius + 1)
    ContDiff ℝ ∞ ((weightX ρ) a b P) ∧ ContDiff ℝ ∞ ((weightY ρ) b P) ∧
    tsupport ((weightX ρ) a b P) ⊆ Q ∧ tsupport ((weightY ρ) b P) ⊆ Q := by
  have h := ((weight_test ρ) p).1
  have hs : tsupport ((weight ρ) (planeCoordinates p)) ⊆ coordWindow p (ρ.radius + 1) :=
    ((weight_support ρ) p).trans (image_mono (closedBall_subset_closedBall (by linarith)))
  refine ⟨(contDiff_const.add (contDiff_const.mul contDiff_fst)).mul h,
    (contDiff_const.mul contDiff_snd).mul h, ?_, ?_⟩
  · apply Subset.trans _ hs
    apply closure_mono
    intro w hw h0
    exact hw (by rw [weightX, h0, mul_zero])
  · apply Subset.trans _ hs
    apply closure_mono
    intro w hw h0
    exact hw (by rw [weightY, h0, mul_zero])

open WP.V5.Stage1.FermiCollar
theorem weightedMean_weak_derivative {g : Plane → ℝ} {gx gy : Plane → ℂ}
    (h : WeakGradientOn upperPlane (fun w => (g w : ℂ)) gx gy)
    (p : ℍ) (a b : ℝ) :
    let P := planeCoordinates p
    (fderiv ℝ ((weightedMean ρ) g) P (affineField a b P) : ℂ) =
      ∫ w, gx w * ((weightX ρ) a b P w : ℂ) + gy w * ((weightY ρ) b P w : ℂ) := by
  let P := planeCoordinates p
  let X := (weightX ρ) a b P
  let Y := (weightY ρ) b P
  let f := fun w => (g w : ℂ)
  let Q := coordWindow p (ρ.radius + 1)
  have hc : IsCompact Q := coordWindow_compact _ _
  have hu : Q ⊆ upperPlane := coordWindow_upper _ _
  obtain ⟨hx, hy, hX, hY⟩ := (weight_affine_tests ρ) a b p
  have hcx : HasCompactSupport X := hc.of_isClosed_subset (isClosed_tsupport _) hX
  have hcy : HasCompactSupport Y := hc.of_isClosed_subset (isClosed_tsupport _) hY
  have hsx : tsupport X ⊆ upperPlane := hX.trans hu
  have hsy : tsupport Y ⊆ upperPlane := hY.trans hu
  have h₁ := actual_test_mul_integrable upperPlane_open X hx hcx hsx gx h.2.1
  have h₂ := actual_test_mul_integrable upperPlane_open Y hy hcy hsy gy h.2.2.1
  have h₃ := weak_test_direction_integrable h.1 X hx hcx hsx (1, 0)
  have h₄ := weak_test_direction_integrable h.1 Y hy hcy hsy (0, 1)
  have ex := (weakGradientOn_full_formula h X hx hcx hsx).1
  have ey := (weakGradientOn_full_formula h Y hy hcy hsy).2
  have hg : LocallyIntegrableOn g upperPlane volume := Complex.reCLM.locallyIntegrableOn_comp h.1
  change (fderiv ℝ ((weightedMean ρ) g) P (affineField a b P) : ℂ) =
    ∫ w, gx w * (X w : ℂ) + gy w * (Y w : ℂ)
  have he : (∫ w, gx w * (X w : ℂ) + gy w * (Y w : ℂ)) =
      ∫ w in Q, -(f w * (testX X w : ℂ) + f w * (testY Y w : ℂ)) := by
    rw [integral_add h₁ h₂, setIntegral_eq_integral_of_forall_compl_eq_zero, integral_neg]
    · unfold f testX testY
      rw [integral_add h₃ h₄]
      unfold testX at ex
      unfold testY at ey
      rw [ex, ey]
      ring
    · intro w hw
      have h1 : w ∉ tsupport X := mt (@hX w) hw
      have h2 : w ∉ tsupport Y := mt (@hY w) hw
      simp [testX, testY, fderiv_of_notMem_tsupport ℝ h1, fderiv_of_notMem_tsupport ℝ h2]
  rw [he, (weightedMean_deriv_apply ρ) hg p, ← integral_complex_ofReal]
  apply setIntegral_congr_fun hc.measurableSet
  intro w hw
  dsimp only [P]
  rw [(weight_divergence ρ) a b _ _ (show planeCoordinates p ∈ upperPlane from p.im_pos) (hu hw)]
  simp [X, Y, f, P, mul_add]

theorem field_integral {g : Plane → ℝ} {gx gy : Plane → ℂ}
    (h : WeakGradientOn upperPlane (fun w => (g w : ℂ)) gx gy)
    (p : ℍ) (a b : ℝ) :
    let P := planeCoordinates p
    (fderiv ℝ ((weightedMean ρ) g) P (affineField a b P) : ℂ) =
      ∫ w, (pointKernel ρ) p w • fieldDerivative a b gx gy w := by
  let P := planeCoordinates p
  let X := (weightX ρ) a b P
  let Y := (weightY ρ) b P
  let H (w : Plane) := gx w * (X w : ℂ) + gy w * (Y w : ℂ)
  have hc := coordWindow_compact p (ρ.radius + 1)
  have hu := coordWindow_upper p (ρ.radius + 1)
  obtain ⟨hx, hy, hX, hY⟩ := (weight_affine_tests ρ) a b p
  have hcx : HasCompactSupport X := hc.of_isClosed_subset (isClosed_tsupport _) hX
  have hcy : HasCompactSupport Y := hc.of_isClosed_subset (isClosed_tsupport _) hY
  have hi : Integrable H :=
    (actual_test_mul_integrable upperPlane_open X hx hcx (hX.trans hu) gx h.2.1).add
      (actual_test_mul_integrable upperPlane_open Y hy hcy (hY.trans hu) gy h.2.2.1)
  have hs (w : Plane) (hw : w ∉ upperPlane) : H w = 0 := by
    have hx0 : w ∉ tsupport X := fun h => hw (hu (hX h))
    have hy0 : w ∉ tsupport Y := fun h => hw (hu (hY h))
    simp [H, image_eq_zero_of_notMem_tsupport hx0, image_eq_zero_of_notMem_tsupport hy0]
  dsimp only
  rw [(weightedMean_weak_derivative ρ) h]
  refine (integral_weighted_planeCoordinates hi.restrict.aestronglyMeasurable hs).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [] with w
  have hn : (w.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.im_pos.ne'
  simp only [H, X, Y, weightX, weightY, P, (weight_actual ρ),
    Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_div, fieldDerivative]
  simp only [planeCoordinates]
  field_simp

end WP.V5.Spectral.PlanarCutoffs.TimeOne.Compact
