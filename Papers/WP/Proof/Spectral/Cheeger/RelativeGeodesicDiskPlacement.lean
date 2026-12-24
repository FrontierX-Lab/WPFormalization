import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualDiskMotion

/-! Compress a finite family in one actual lifted disk chart. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- After the contractible family has been placed inside a single embedded
lifted disk, the same affine contraction moves every member. All nesting
relations are preserved by the common ambient isotopy. -/
theorem exists_ambient_disk_compression
    (hExtend : SmoothMulticurveIsotopyExtension Γ C)
    (center : ℍ) (radius scale : ℝ) (hScale : 0 < scale) (hScaleLe : scale ≤ 1)
    (hChart : Set.InjOn (OrbitSurface.projection Γ)
      ((↑) ⁻¹' (ball (center : ℂ) radius) : Set ℍ))
    (hInside : OrbitSurface.projection Γ '' ((↑) ⁻¹' (ball (center : ℂ) radius) : Set ℍ) ⊆
      interior (imageDomain Γ C))
    {n : ℕ} (q : Fin n → C(ℝ, ℍ))
    (hSmooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun s => (q i s : ℂ)))
    (hReg : ∀ i s, deriv (fun u => (q i u : ℂ)) s ≠ 0)
    (hPeriod : ∀ i, Function.Periodic (q i) 1)
    (hSimple : ∀ i, Set.InjOn (q i) (Ico 0 1))
    (hDisjoint : Pairwise (fun i j => Disjoint (range (q i)) (range (q j))))
    (hDisk : ∀ i s, (q i s : ℂ) ∈ ball (center : ℂ) radius) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ OrbitSurface.projection Γ '' ((↑) ⁻¹' (ball (center : ℂ) radius) : Set ℍ) →
        A.map t x = x) ∧
      ∀ (i : Fin n) (t : unitInterval) (s : ℝ),
        (A.coverLift (t, q i s) : ℂ) = (center : ℂ) +
          ((1 - (1 - scale) * Real.smoothTransition t.val : ℝ) : ℂ) *
            ((q i s : ℂ) - center) := by
  let a (t : ℝ) := 1 - (1 - scale) * Real.smoothTransition t
  have ha (t : ℝ) : 0 < a t ∧ a t ≤ 1 := by
    have hNonneg : 0 ≤ 1 - scale := sub_nonneg.mpr hScaleLe
    constructor
    · have hMul := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) hNonneg
      dsimp [a]
      linarith
    · exact sub_le_self _ (mul_nonneg hNonneg (Real.smoothTransition.nonneg t))
  let w (i : Fin n) (p : ℝ × ℝ) : ℂ :=
    (center : ℂ) + (a p.1 : ℂ) * ((q i p.2 : ℂ) - center)
  have hw (i : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (w i) := by
    have hTime : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
    have ha' : ContDiff ℝ (⊤ : ℕ∞) a := by dsimp [a]; fun_prop
    have hAngle := (hSmooth i).comp (contDiff_snd : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => p.2))
    exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp (ha'.comp contDiff_fst)).mul
      (hAngle.sub contDiff_const))
  have hIm (i : Fin n) (p : ℝ × ℝ) : 0 < (w i p).im := by
    have hc := center.im_pos
    have hq := (q i p.2).im_pos
    have hmem := ha p.1
    have hm := mul_pos hmem.1 hq
    have hn := mul_nonneg (sub_nonneg.mpr hmem.2) hc.le
    simp only [w, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im, zero_mul]
    change 0 < center.im + (a p.1 * ((q i p.2).im - center.im) + 0)
    linarith only [hm, hn]
  let L (i : Fin n) : C(ℝ × ℝ, ℍ) :=
    ⟨fun p => ⟨w i p, hIm i p⟩,
      UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr (hw i).continuous⟩
  have hC (i : Fin n) (t s : ℝ) : (L i (t, s) : ℂ) = w i (t, s) := rfl
  have hWInj (i j : Fin n) (t s u : ℝ) (he : L i (t, s) = L j (t, u)) : q i s = q j u := by
    have h' := congrArg ((↑) : ℍ → ℂ) he
    rw [hC, hC] at h'
    change (center : ℂ) + (a t : ℂ) * ((q i s : ℂ) - center) =
      (center : ℂ) + (a t : ℂ) * ((q j u : ℂ) - center) at h'
    have hSub := mul_left_cancel₀ (by exact_mod_cast (ha t).1.ne' : (a t : ℂ) ≠ 0)
      (add_left_cancel h')
    apply UpperHalfPlane.ext
    exact sub_left_inj.mp hSub
  let U : Set ℍ := (↑) ⁻¹' ball (center : ℂ) radius
  let O := OrbitSurface.projection Γ '' U
  have hMem (i : Fin n) (t s : ℝ) : L i (t, s) ∈ U := by
    change (L i (t, s) : ℂ) ∈ ball (center : ℂ) radius
    rw [hC, mem_ball, dist_eq_norm]
    change ‖(center : ℂ) + (a t : ℂ) * ((q i s : ℂ) - center) - center‖ < radius
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha t).1]
    have hd := (mem_ball.mp (hDisk i s))
    rw [dist_eq_norm] at hd
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha t).2).trans_lt hd
  have hRegL (i : Fin n) (t s : ℝ) : deriv (fun u => (L i (t, u) : ℂ)) s ≠ 0 := by
    have hD : DifferentiableAt ℝ (fun s => (q i s : ℂ)) s :=
      (hSmooth i).contDiffAt.differentiableAt (by simp)
    have hDeriv := ((hD.hasDerivAt.sub_const (center : ℂ)).const_mul (a t : ℂ)).const_add (center : ℂ)
    change deriv (fun u => (center : ℂ) + (a t : ℂ) * ((q i u : ℂ) - center)) s ≠ 0
    rw [hDeriv.deriv]
    exact mul_ne_zero (by exact_mod_cast (ha t).1.ne') (hReg i s)
  have hPeriodL (i : Fin n) (t : ℝ) :
      Function.Periodic (fun u => OrbitSurface.projection Γ (L i (t, u))) 1 := by
    intro s
    apply congrArg (OrbitSurface.projection Γ)
    apply UpperHalfPlane.ext
    change w i (t, s + 1) = w i (t, s)
    dsimp [w]
    rw [hPeriod i s]
  have hInjL (i : Fin n) (t : ℝ) :
      Set.InjOn (fun u => OrbitSurface.projection Γ (L i (t, u))) (Ico 0 1) := by
    intro s hs u hu he
    exact hSimple i hs hu (hWInj i i t s u (hChart (hMem i t s) (hMem i t u) he))
  have hDisjL (t : ℝ) : Pairwise (fun i j =>
      Disjoint (range (fun s => OrbitSurface.projection Γ (L i (t, s))))
        (range (fun s => OrbitSurface.projection Γ (L j (t, s))))) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨s, rfl⟩ ⟨u, he⟩
    have hd := hWInj i j t s u (hChart (hMem i t s) (hMem j t u) he.symm)
    exact Set.disjoint_left.mp (hDisjoint hij) (mem_range_self s) ⟨u, hd.symm⟩
  have ha0 {t : ℝ} (ht : t ≤ 0) : a t = 1 := by simp [a, Real.smoothTransition.zero_of_nonpos ht]
  have ha1 {t : ℝ} (ht : 1 ≤ t) : a t = scale := by
    simp [a, Real.smoothTransition.one_of_one_le ht]
  have hFlat0 (i : Fin n) (t s : ℝ) (ht : t ≤ 0) : L i (t, s) = L i (0, s) := by
    apply UpperHalfPlane.ext
    change w i (t, s) = w i (0, s)
    dsimp [w]
    rw [ha0 ht, ha0 le_rfl]
  have hFlat1 (i : Fin n) (t s : ℝ) (ht : 1 ≤ t) : L i (t, s) = L i (1, s) := by
    apply UpperHalfPlane.ext
    change w i (t, s) = w i (1, s)
    dsimp [w]
    rw [ha1 ht, ha1 le_rfl]
  have hOpen : IsOpen O := (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
    (isOpen_ball.preimage UpperHalfPlane.continuous_coe)
  obtain ⟨A, hFix, hAction⟩ := hExtend O hOpen hInside L hw hRegL hPeriodL hInjL hDisjL
    (fun i t s => mem_image_of_mem _ (hMem i t s)) hFlat0 hFlat1
  refine ⟨A, hFix, ?_⟩
  intro i t s
  have hL0 : L i (0, s) = q i s := by
    apply UpperHalfPlane.ext
    change w i (0, s) = _
    simp only [w, ha0 le_rfl, Complex.ofReal_one, one_mul]
    ring
  have hProjected :
      OrbitSurface.projection Γ ∘ (fun t : unitInterval => A.coverLift (t, q i s)) =
      OrbitSurface.projection Γ ∘ (fun t : unitInterval => L i (t.val, s)) := by
    funext t
    rw [Function.comp_apply, Function.comp_apply, A.coverLift_projected, ← hL0]
    exact hAction i t s
  have hLift := (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
    (A.coverLift.continuous.comp (continuous_id.prodMk continuous_const))
    ((L i).continuous.comp (continuous_subtype_val.prodMk continuous_const)) hProjected 0
    ((A.coverLift_zero _).trans hL0.symm)
  exact (congrArg ((↑) : ℍ → ℂ) (congrFun hLift t)).trans (hC i t.val s)

private def diskShrinkHeight (a : ℍ) (q : ℝ → ℍ) (u t : ℝ) : ℝ :=
  a.im + u * ((q t).im - a.im)

private def diskShrinkHorizontal (a : ℍ) (q : ℝ → ℍ) (u t : ℝ) : ℝ :=
  a.re + u * ((q t).re - a.re)

private theorem diskShrinkHeight_pos (a : ℍ) (q : ℝ → ℍ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    0 < diskShrinkHeight a q u t := by
  by_cases h : u = 0
  · simpa [diskShrinkHeight, h] using a.im_pos
  have hq := mul_pos (lt_of_le_of_ne hu.1 (Ne.symm h)) (q t).im_pos
  have ha := mul_nonneg (sub_nonneg.mpr hu.2) a.im_pos.le
  unfold diskShrinkHeight
  linarith only [hq, ha]

/-- The log-height coordinates of the actual disk homothety. -/
def diskShrinkCurve (a : ℍ) (q : ℝ → ℍ) (hq : ContDiff ℝ 1 (fun t => (q t : ℂ)))
    (hClosed : q 0 = q 1) (u : Icc (0 : ℝ) 1) : LiftedCurve where
  radial t := Real.log (diskShrinkHeight a q u.val t)
  longitudinal := diskShrinkHorizontal a q u.val
  radial_smooth := by
    have hIm : ContDiff ℝ 1 (fun t => (q t).im) := Complex.imCLM.contDiff.comp hq
    exact (contDiff_const.add (contDiff_const.mul (hIm.sub contDiff_const))).log
      (fun t => (diskShrinkHeight_pos a q u.property t).ne')
  longitudinal_smooth := by
    have hRe : ContDiff ℝ 1 (fun t => (q t).re) := Complex.reCLM.contDiff.comp hq
    exact contDiff_const.add (contDiff_const.mul (hRe.sub contDiff_const))
  radial_closed := by dsimp [diskShrinkHeight]; rw [hClosed]

theorem diskShrinkCurve_displacement (a : ℍ) (q : ℝ → ℍ)
    (hq : ContDiff ℝ 1 (fun t => (q t : ℂ))) (hClosed : q 0 = q 1)
    (u : Icc (0 : ℝ) 1) : (diskShrinkCurve a q hq hClosed u).displacement = 0 := by
  unfold LiftedCurve.displacement
  change diskShrinkHorizontal a q u.val 1 - diskShrinkHorizontal a q u.val 0 = 0
  unfold diskShrinkHorizontal
  rw [hClosed, sub_self]

theorem diskShrinkCurve_point (a : ℍ) (q : ℝ → ℍ)
    (hq : ContDiff ℝ 1 (fun t => (q t : ℂ))) (hClosed : q 0 = q 1)
    (u : Icc (0 : ℝ) 1) (t : ℝ) :
    ((logHeightPoint ((diskShrinkCurve a q hq hClosed u).radial t)
      ((diskShrinkCurve a q hq hClosed u).longitudinal t) : ℍ) : ℂ) =
      (a : ℂ) + (u.val : ℂ) * ((q t : ℂ) - a) := by
  apply Complex.ext
  · simp [logHeightPoint, diskShrinkCurve, diskShrinkHorizontal]
  · change Real.exp (Real.log (diskShrinkHeight a q u.val t)) = _
    rw [Real.exp_log (diskShrinkHeight_pos a q u.property t)]
    simp [diskShrinkHeight]

private def diskEuclideanSpeed (q : ℝ → ℍ) (t : ℝ) : ℝ :=
  Real.sqrt (deriv (fun t => (q t).re) t ^ 2 + deriv (fun t => (q t).im) t ^ 2)

private theorem diskEuclideanSpeed_continuous (q : ℝ → ℍ)
    (hq : ContDiff ℝ 1 (fun t => (q t : ℂ))) :
    Continuous (diskEuclideanSpeed q) := by
  have hRe : ContDiff ℝ 1 (fun t => (q t).re) := Complex.reCLM.contDiff.comp hq
  have hIm : ContDiff ℝ 1 (fun t => (q t).im) := Complex.imCLM.contDiff.comp hq
  unfold diskEuclideanSpeed
  exact Real.continuous_sqrt.comp (((hRe.continuous_deriv (by simp)).pow 2).add
    ((hIm.continuous_deriv (by simp)).pow 2))

private theorem diskShrinkCurve_speed (a : ℍ) (q : ℝ → ℍ)
    (hq : ContDiff ℝ 1 (fun t => (q t : ℂ))) (hClosed : q 0 = q 1)
    (u : Icc (0 : ℝ) 1) (t : ℝ) :
    (diskShrinkCurve a q hq hClosed u).logHeightSpeed t =
      u.val * diskEuclideanSpeed q t / diskShrinkHeight a q u.val t := by
  let H := diskShrinkHeight a q u.val
  have hPos : 0 < H t := diskShrinkHeight_pos a q u.property t
  have hRe : ContDiff ℝ 1 (fun t => (q t).re) := Complex.reCLM.contDiff.comp hq
  have hIm : ContDiff ℝ 1 (fun t => (q t).im) := Complex.imCLM.contDiff.comp hq
  have hReDiff := (hRe.contDiffAt (x := t)).differentiableAt (by norm_num)
  have hImDiff := (hIm.contDiffAt (x := t)).differentiableAt (by norm_num)
  have hX : HasDerivAt (diskShrinkHorizontal a q u.val)
      (u.val * deriv (fun t => (q t).re) t) t :=
    ((hReDiff.hasDerivAt.sub_const a.re).const_mul u.val).const_add a.re
  have hY : HasDerivAt H (u.val * deriv (fun t => (q t).im) t) t :=
    ((hImDiff.hasDerivAt.sub_const a.im).const_mul u.val).const_add a.im
  have hLog := hY.log hPos.ne'
  change Real.sqrt ((deriv (diskShrinkHorizontal a q u.val) t ^ 2 +
    (Real.exp (Real.log (H t)) * deriv (fun s => Real.log (H s)) t) ^ 2) /
    (Real.exp (Real.log (H t))) ^ 2) = _
  rw [hX.deriv, hLog.deriv, Real.exp_log hPos]
  rw [show H t * (u.val * deriv (fun t => (q t).im) t / H t) =
    u.val * deriv (fun t => (q t).im) t from mul_div_cancel₀ _ hPos.ne']
  rw [show (u.val * deriv (fun t => (q t).re) t) ^ 2 +
      (u.val * deriv (fun t => (q t).im) t) ^ 2 =
      u.val ^ 2 * (deriv (fun t => (q t).re) t ^ 2 + deriv (fun t => (q t).im) t ^ 2) by ring,
    Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg u.val), Real.sqrt_sq u.property.1,
    Real.sqrt_sq hPos.le]
  rfl

/-- At unit scale the log-height curve records the actual Poincaré
speed of its original smooth upper half-plane parametrization. -/
theorem diskShrinkCurve_speed_at_unity (a : ℍ) (q : ℝ → ℍ)
    (hq : ContDiff ℝ 1 (fun t => (q t : ℂ))) (hClosed : q 0 = q 1) (t : ℝ) :
    (diskShrinkCurve a q hq hClosed ⟨1, zero_le_one, le_rfl⟩).logHeightSpeed t =
      ‖deriv (fun t => (q t : ℂ)) t‖ / (q t).im := by
  rw [diskShrinkCurve_speed]
  have hd := (hq.differentiable (by simp) t).hasDerivAt
  have hRe := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).deriv
  have hIm := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd).deriv
  change deriv (fun t => (q t).re) t = (deriv (fun t => (q t : ℂ)) t).re at hRe
  change deriv (fun t => (q t).im) t = (deriv (fun t => (q t : ℂ)) t).im at hIm
  simp only [diskEuclideanSpeed,diskShrinkHeight,one_mul,add_sub_cancel,hRe,hIm,
    Complex.norm_def,Complex.normSq_apply,pow_two]

/-- The terminal hyperbolic length of a fixed smooth lifted loop tends
to zero under the actual disk homothety as the scale tends to zero. -/
theorem diskShrinkCurve_speedIntegral_tendsto (a : ℍ) (q : ℝ → ℍ)
    (hq : ContDiff ℝ 1 (fun t => (q t : ℂ))) (hClosed : q 0 = q 1)
    (u : ℕ → Icc (0 : ℝ) 1) (hu : Tendsto (fun k => (u k).val) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ t in (0 : ℝ)..1,
      (diskShrinkCurve a q hq hClosed (u k)).logHeightSpeed t) atTop (𝓝 0) := by
  have hIm : Continuous (fun t => (q t).im) :=
    (Complex.imCLM.contDiff.comp hq).continuous
  obtain ⟨s, _, hs⟩ := (isCompact_Icc (α := ℝ)).exists_isMinOn
    (nonempty_Icc.mpr zero_le_one : (Icc (0 : ℝ) 1).Nonempty) hIm.continuousOn
  let m := min a.im (q s).im
  have hm : 0 < m := lt_min a.im_pos (q s).im_pos
  have hMin (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      m ≤ diskShrinkHeight a q (u k).val t := by
    have hx : m ≤ (q t).im := (min_le_right _ _).trans (hs ht)
    have ha : m ≤ a.im := min_le_left _ _
    have hq := mul_le_mul_of_nonneg_left hx (u k).property.1
    have hA := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (u k).property.2)
    unfold diskShrinkHeight
    linarith only [hq, hA]
  let len := ∫ t in (0 : ℝ)..1, diskEuclideanSpeed q t
  have hLen (k : ℕ) : Continuous (diskShrinkCurve a q hq hClosed (u k)).logHeightSpeed := by
    change Continuous (fun t => (diskShrinkCurve a q hq hClosed (u k)).logHeightSpeed t)
    simp_rw [diskShrinkCurve_speed]
    have hH : Continuous (diskShrinkHeight a q (u k).val) :=
      continuous_const.add ((hIm.sub continuous_const).const_mul _)
    exact ((diskEuclideanSpeed_continuous q hq).const_mul _).div hH
      (fun t => (diskShrinkHeight_pos a q (u k).property t).ne')
  refine squeeze_zero (fun k => intervalIntegral.integral_nonneg zero_le_one
    (fun t ht => Real.sqrt_nonneg _))
    (fun k => ?_) (by simpa only [zero_mul] using hu.mul_const (len / m))
  have hB : (u k).val * (len / m) =
      ∫ t in (0 : ℝ)..1, (u k).val * diskEuclideanSpeed q t / m := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
    ring
  rw [hB]
  apply intervalIntegral.integral_mono_on zero_le_one ((hLen k).intervalIntegrable _ _)
    ((((diskEuclideanSpeed_continuous q hq).const_mul _).div_const _).intervalIntegrable _ _)
  intro t ht
  rw [diskShrinkCurve_speed]
  exact div_le_div_of_nonneg_left (mul_nonneg (u k).property.1 (Real.sqrt_nonneg _))
    hm (hMin k t ht)

/-- Supply the vanishing terminal trace for the actual common contraction
of an already positioned contractible family. The original curve records
the lift before the ambient placement. -/
def StraighteningTrace.of_disk_compression (original : LiftedCurve)
    (hOriginal : original.displacement = 0) (center : ℍ) (q : ℝ → ℍ)
    (hq : ContDiff ℝ 1 (fun t => (q t : ℂ))) (hClosed : q 0 = q 1)
    (u : ℕ → Icc (0 : ℝ) 1) (hu : Tendsto (fun k => (u k).val) atTop (𝓝 0)) :
    StraighteningTrace :=
  .contractible original (fun k => diskShrinkCurve center q hq hClosed (u k))
    hOriginal (fun k => diskShrinkCurve_displacement center q hq hClosed (u k))
    (diskShrinkCurve_speedIntegral_tendsto center q hq hClosed u hu)

/-- The successive contractions of a disk family have nested closed
supports whose intersection is precisely the projected center. Each
motion takes the previous actual lifted curve to the next one. -/
theorem exists_ambient_disk_compression_sequence
    (hExtend : SmoothMulticurveIsotopyExtension Γ C)
    (center : ℍ) (radius chartRadius : ℝ) (hRadius : 0 < radius)
    (hChartRadius : radius < chartRadius) (hHeight : radius < center.im)
    (hChart : InjOn (OrbitSurface.projection Γ)
      ((↑) ⁻¹' (ball (center : ℂ) chartRadius) : Set ℍ))
    (hInside : OrbitSurface.projection Γ '' ((↑) ⁻¹' (ball (center : ℂ) chartRadius) : Set ℍ) ⊆
      interior (imageDomain Γ C))
    (u : ℕ → Icc (0 : ℝ) 1) (hPositive : ∀ k, 0 < (u k).val)
    (hAnti : Antitone fun k => (u k).val) (hZero : Tendsto (fun k => (u k).val) atTop (𝓝 0))
    {n : ℕ} (q : Fin n → C(ℝ, ℍ))
    (hSmooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun s => (q i s : ℂ)))
    (hReg : ∀ i s, deriv (fun v => (q i v : ℂ)) s ≠ 0)
    (hPeriod : ∀ i, Function.Periodic (q i) 1)
    (hSimple : ∀ i, InjOn (q i) (Ico 0 1))
    (hDisjoint : Pairwise (fun i j => Disjoint (range (q i)) (range (q j))))
    (hDisk : ∀ i s, (q i s : ℂ) ∈ ball (center : ℂ) radius) :
    let region (k : ℕ) := OrbitSurface.projection Γ ''
      ((↑) ⁻¹' closedBall (center : ℂ) ((u k).val * radius) : Set ℍ)
    ∃ Q : ℕ → Fin n → C(ℝ, ℍ), ∃ A : ℕ → CompactCutIsotopy Γ C,
      (∀ k i s, (Q k i s : ℂ) = (center : ℂ) + ((u k).val : ℂ) * ((q i s : ℂ) - center)) ∧
      (∀ k, IsClosed (region k)) ∧ Antitone region ∧
      (⋂ k, region k) = {OrbitSurface.projection Γ center} ∧
      (∀ k i s, OrbitSurface.projection Γ (Q k i s) ∈ region k) ∧
      (∀ k t x, x ∉ region k → (A k).map t x = x) ∧
      (∀ k i s, (A k).coverLift (1, Q k i s) = Q (k + 1) i s) := by
  clear hExtend hSmooth hReg hSimple hDisjoint
  exact exists_ambient_disk_compression_sequence_explicit Γ (C := C) center radius chartRadius
    hRadius hChartRadius hHeight hChart hInside u hPositive hAnti hZero q hPeriod hDisk

end WP.Spectral.RelativeGeodesic
