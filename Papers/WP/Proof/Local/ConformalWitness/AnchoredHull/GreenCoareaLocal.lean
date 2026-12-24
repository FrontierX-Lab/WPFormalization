import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenCoareaAreaChart
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenArcLengthMeasure

/-! Physical local coarea for the original Green function, with all measures
on the original quotient and its actual Green level sets. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ENNReal Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

theorem greenGradientNorm_measurable
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (o : OrbitSurface Γ)
    (u : OrbitSurface Γ → ℝ)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ)) :
    Measurable (greenGradientNorm Γ U o u hHarmonic) := by
  classical
  let O := U \ {o}
  let w := greenGradientNorm Γ U o u hHarmonic
  have hMeas : Measurable (O.piecewise w (fun _ => 0)) :=
    (greenGradientNorm_continuousOn Γ U o u hHarmonic hU).measurable_piecewise
      continuous_const.continuousOn (hU.sdiff isClosed_singleton).measurableSet
  convert hMeas using 1
  ext q
  by_cases hq : q ∈ O
  · simp [hq, w]
  · obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
    simp only [Set.piecewise, hq, ite_false, w, greenGradientNorm,
      OrbitSurface.descend_projection]
    exact ite_eq_right hq

/-- In a genuine embedded regular chart the physical area integral times
the Green gradient disintegrates into original Hausdorff¹ level integrals.
The chart may be restricted to any Borel subset. -/
theorem actual_green_coarea_local_chart
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (o : OrbitSurface Γ)
    (u : OrbitSurface Γ → ℝ)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (e : OpenPartialHomeomorph ℂ (ℝ × ℝ))
    (hFirst : ∀ z : ℂ, (e z).1 = realComplexLift Γ u z)
    (W : Set (ℝ × ℝ)) (hW : IsOpen W) (hWt : W ⊆ e.target)
    (hInv : ContDiffOn ℝ 1 e.symm W)
    (hFwd : ∀ p ∈ W, DifferentiableAt ℝ e (e.symm p))
    (hPos : ∀ p ∈ W, 0 < (e.symm p).im)
    (hDomain : ∀ p ∈ W, OrbitSurface.projection Γ (UpperHalfPlane.ofComplex (e.symm p)) ∈ U \ {o})
    (hInj : InjOn (fun p => OrbitSurface.projection Γ (UpperHalfPlane.ofComplex (e.symm p))) W)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (hSub : S ⊆ W)
    (G : OrbitSurface Γ → ℝ≥0∞) (hG : Measurable G) :
    let f := fun p => OrbitSurface.projection Γ (UpperHalfPlane.ofComplex (e.symm p))
    let w := greenGradientNorm Γ U o u hHarmonic
    let F (t : ℝ) := ∫⁻ q in (f '' S) ∩ {q | u q = t}, G q ∂Measure.hausdorffMeasure 1
    Measurable F ∧
      (∫⁻ q in f '' S, ENNReal.ofReal (w q) * G q ∂OrbitSurface.area Γ) = ∫⁻ t, F t := by
  classical
  let g : ℝ × ℝ → ℂ := e.symm
  let γ (p : ℝ × ℝ) := UpperHalfPlane.ofComplex (g p)
  let f := OrbitSurface.projection Γ ∘ γ
  let w := greenGradientNorm Γ U o u hHarmonic
  let V := fderiv ℝ g
  let D (p : ℝ × ℝ) := (Complex.reCLM.prod Complex.imCLM).comp (V p)
  let speed (p : ℝ × ℝ) := ‖V p (0, 1)‖ / (g p).im
  let Q (p : ℝ × ℝ) := ENNReal.ofReal (speed p) * G (f p)
  have hγ (p : ℝ × ℝ) (hp : p ∈ W) : (γ p : ℂ) = g p :=
    congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hPos p hp))
  have hY (p : ℝ × ℝ) (hp : p ∈ W) : (γ p).im = (g p).im := congrArg Complex.im (hγ p hp)
  have hL (p : ℝ × ℝ) (hp : p ∈ W) : u (f p) = p.1 := by
    change u (OrbitSurface.projection Γ (γ p)) = p.1
    rw [← realComplexLift_projection Γ u (γ p), hγ p hp, ← hFirst, e.right_inv (hWt hp)]
  have hSmo (p : ℝ × ℝ) (hp : p ∈ W) : ContDiffAt ℝ 1 g p := hInv.contDiffAt (hW.mem_nhds hp)
  have hE (p : ℝ × ℝ) (hp : p ∈ W) : (e ∘ g) =ᶠ[𝓝 p] id := by
    filter_upwards [hW.mem_nhds hp] with q hq
    exact e.right_inv (hWt hq)
  have hComp (p : ℝ × ℝ) (hp : p ∈ W) :
      (fderiv ℝ (realComplexLift Γ u) (g p)).comp (V p) = ContinuousLinearMap.fst ℝ ℝ ℝ := by
    have hH := (hHarmonic (γ p) (hDomain p hp)).1.differentiableAt (by norm_num)
    rw [hγ p hp] at hH
    have hDer := hH.hasFDerivAt.comp p ((hSmo p hp).differentiableAt (by norm_num)).hasFDerivAt
    have hEq : (realComplexLift Γ u) ∘ g =ᶠ[𝓝 p] Prod.fst := by
      filter_upwards [hE p hp] with q hq
      exact (hFirst (g q)).symm.trans (congrArg Prod.fst hq)
    exact (hDer.congr_of_eventuallyEq hEq.symm).unique (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hNZ (p : ℝ × ℝ) (hp : p ∈ W) : V p (0, 1) ≠ 0 := by
    have hDer := (hFwd p hp).hasFDerivAt.comp p ((hSmo p hp).differentiableAt (by norm_num)).hasFDerivAt
    have hId := (hDer.congr_of_eventuallyEq (hE p hp).symm).unique (hasFDerivAt_id p)
    intro hZ
    have hEval := congrArg (fun A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => (A (0, 1)).2) hId
    change ((fderiv ℝ e (g p)) (V p (0, 1))).2 = 1 at hEval
    rw [hZ, map_zero] at hEval
    exact zero_ne_one hEval
  have hF : ContinuousOn f W := fun p hp =>
    ((OrbitSurface.continuous_projection Γ).continuousAt.comp
      ((UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ)) (hPos p hp)).continuousAt.comp
        (hSmo p hp).continuousAt)).continuousWithinAt
  have hV : ContinuousOn V W := hInv.continuousOn_fderiv_of_isOpen hW le_rfl
  have hSp : ContinuousOn speed W :=
    ((hV.clm_apply continuous_const.continuousOn).norm).div
      (Complex.continuous_im.comp_continuousOn hInv.continuousOn) (fun p hp => (hPos p hp).ne')
  have hWM : Measurable w := greenGradientNorm_measurable Γ U hU o u hHarmonic
  have hA := actual_quotient_chart_area_lintegral Γ g W hW hInv hPos hInj S hS hSub
    (fun q => ENNReal.ofReal (w q) * G q) (hWM.ennreal_ofReal.mul hG)
  change (∫⁻ q in f '' S, ENNReal.ofReal (w q) * G q ∂OrbitSurface.area Γ) =
    ∫⁻ p in S, ENNReal.ofReal (|(D p).det| / (g p).im ^ 2) *
      (ENNReal.ofReal (w (f p)) * G (f p)) at hA
  have hEQ : (∫⁻ p in S, ENNReal.ofReal (|(D p).det| / (g p).im ^ 2) *
      (ENNReal.ofReal (w (f p)) * G (f p))) = ∫⁻ p in S, Q p := by
    apply setLIntegral_congr_fun hS
    intro p hp
    have hJ := actual_green_coarea_jacobian Γ U o u hHarmonic (γ p) (hDomain p (hSub hp))
      (V p) (by rw [hγ p (hSub hp)]; exact hComp p (hSub hp))
    rw [hY p (hSub hp)] at hJ
    change |(D p).det| / (g p).im ^ 2 * w (f p) = speed p at hJ
    change ENNReal.ofReal (|(D p).det| / (g p).im ^ 2) *
      (ENNReal.ofReal (w (f p)) * G (f p)) = ENNReal.ofReal (speed p) * G (f p)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hJ]
  let k := S.indicator Q
  have hArea : (∫⁻ q in f '' S, ENNReal.ofReal (w q) * G q ∂OrbitSurface.area Γ) =
      ∫⁻ p, k p ∂(volume : Measure ℝ).prod volume := by
    rw [hA, hEQ, ← lintegral_indicator hS]
    rfl
  have hk : Measurable k := by
    let c := S.piecewise speed (fun _ => 0)
    let F := S.piecewise f (fun _ => OrbitSurface.projection Γ UpperHalfPlane.I)
    have hc : Measurable c := (hSp.mono hSub).measurable_piecewise continuous_const.continuousOn hS
    have hFM : Measurable F := (hF.mono hSub).measurable_piecewise continuous_const.continuousOn hS
    convert hc.ennreal_ofReal.mul (hG.comp hFM) using 1
    ext p
    by_cases h : p ∈ S <;> simp [k, c, F, h, Q]
  have hSlice (t : ℝ) : (∫⁻ s : ℝ, k (t,s)) =
      ∫⁻ q in (f '' S) ∩ {q | u q = t}, G q ∂Measure.hausdorffMeasure 1 := by
    let J := (fun s : ℝ => (t, s)) ⁻¹' W
    let St := (fun s : ℝ => (t, s)) ⁻¹' S
    let γt (s : ℝ) := γ (t,s)
    let vt (s : ℝ) := V (t,s) (0,1)
    let ft := OrbitSurface.projection Γ ∘ γt
    have hJC : Continuous (fun s : ℝ => (t,s)) := continuous_const.prodMk continuous_id
    have hJ : IsOpen J := hW.preimage hJC
    have hST : MeasurableSet St := hJC.measurable hS
    have hTJ : St ⊆ J := fun _ hs => hSub hs
    have hEq : ft '' St = (f '' S) ∩ {q | u q = t} := by
      ext q
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨⟨(t,s), hs, rfl⟩, hL (t,s) (hSub hs)⟩
      · rintro ⟨⟨p,hp,rfl⟩, he⟩
        have ht : p.1 = t := (hL p (hSub hp)).symm.trans he
        have hP : (t,p.2) = p := Prod.ext ht.symm rfl
        exact ⟨p.2, hP.symm ▸ hp, by change f (t,p.2) = f p; rw [hP]⟩
    have hIn : InjOn ft J := by
      intro x hx y hy hxy
      exact congrArg Prod.snd (hInj hx hy hxy)
    have hVC : ContinuousOn vt J :=
      (hV.clm_apply continuous_const.continuousOn).comp hJC.continuousOn (fun _ h => h)
    have hDer (s : ℝ) (hs : s ∈ J) : HasStrictDerivAt (fun r => (γt r : ℂ)) (vt s) s := by
      have hInjD : HasStrictDerivAt (fun r : ℝ => (t,r)) (0,1) s :=
        (hasStrictDerivAt_const s t).prodMk (hasStrictDerivAt_id s)
      have hD := ((hSmo (t,s) hs).hasStrictFDerivAt (by norm_num)).comp_hasStrictDerivAt s hInjD
      have hGerm : (fun r : ℝ => (γt r : ℂ)) =ᶠ[𝓝 s] g ∘ (fun r => (t,r)) := by
        filter_upwards [hJ.mem_nhds hs] with r hr
        exact hγ (t,r) hr
      exact hD.congr_of_eventuallyEq hGerm.symm
    rw [← hEq, actual_quotient_arc_hausdorff_lintegral Γ γt vt J hIn hDer hVC
      (fun s hs => hNZ (t,s) hs) St hST hTJ G hG]
    have hInd : (fun s : ℝ => k (t,s)) = St.indicator (fun s => Q (t,s)) := by
      funext s
      by_cases hs : s ∈ St
      · have hs' : (t,s) ∈ S := hs
        simp only [k, indicator_of_mem hs, indicator_of_mem hs']
      · have hs' : (t,s) ∉ S := hs
        simp only [k, indicator_of_notMem hs, indicator_of_notMem hs']
    rw [hInd, lintegral_indicator hST]
    apply setLIntegral_congr_fun hST
    intro s hs
    change ENNReal.ofReal (‖V (t,s) (0,1)‖ / (g (t,s)).im) * G (ft s) =
      ENNReal.ofReal (‖V (t,s) (0,1)‖ / (γ (t,s)).im) * G (ft s)
    rw [hY (t,s) (hTJ hs)]
  have hFun := funext hSlice
  change Measurable (fun t : ℝ => ∫⁻ q in (f '' S) ∩ {q | u q = t}, G q ∂Measure.hausdorffMeasure 1) ∧
    (∫⁻ q in f '' S, ENNReal.ofReal (w q) * G q ∂OrbitSurface.area Γ) =
      ∫⁻ t : ℝ, ∫⁻ q in (f '' S) ∩ {q | u q = t}, G q ∂Measure.hausdorffMeasure 1
  rw [← hFun, hArea, lintegral_prod k hk.aemeasurable]
  exact ⟨hk.lintegral_prod_right', rfl⟩


end WP.V5.Local.ConformalWitness.AnchoredHull
