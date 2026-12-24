import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTerminalPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicChartRadialMotion
import Papers.WP.Proof.Geometry.ActualCuspAmbientCoordinates

/-! Supported ambient motions in a genuine local chart of the cut surface. -/

noncomputable section
set_option autoImplicit false

open Filter Metric Set
open scoped ContDiff MatrixGroups Manifold Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicCusps (real_contMDiffAt_of_complex)

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- A disk with an injective projection and positive distance from the real
axis gives an actual smooth chart in centered complex coordinates. -/
private theorem exists_projected_disk_chart (center : ℍ) (radius : ℝ)
    (hHeight : radius < center.im)
    (hChart : InjOn (OrbitSurface.projection Γ)
      ((↑) ⁻¹' ball (center : ℂ) radius : Set ℍ)) :
    ∃ e : PartialEquiv (OrbitSurface Γ) ℂ,
      e.source = OrbitSurface.projection Γ '' ((↑) ⁻¹' ball (center : ℂ) radius : Set ℍ) ∧
      e.target = ball (0 : ℂ) radius ∧
      (∀ z, e.symm z = OrbitSurface.projection Γ (UpperHalfPlane.ofComplex (z + center))) ∧
      (∀ x ∈ e.source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) e x) ∧
      ∀ z ∈ e.target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) e.symm z := by
  let g (z : ℂ) := OrbitSurface.projection Γ (UpperHalfPlane.ofComplex (z + center))
  let B := ball (0 : ℂ) radius
  have hPlus (z : ℂ) (hz : z ∈ B) :
      z + (center : ℂ) ∈ ball (center : ℂ) radius ∧ 0 < (z + center).im := by
    have hNorm : ‖z‖ < radius := by simpa [B, mem_ball, dist_zero_right] using hz
    refine ⟨by simpa [mem_ball, dist_eq_norm] using hNorm, ?_⟩
    rw [Complex.add_im]
    change 0 < z.im + center.im
    have hIm := (abs_le.mp (Complex.abs_im_le_norm z)).1
    linarith only [hIm, hNorm, hHeight]
  have hVal (z : ℂ) (hz : z ∈ B) :
      ((UpperHalfPlane.ofComplex (z + center) : ℍ) : ℂ) = z + center :=
    congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hPlus z hz).2)
  have hUpMem (z : ℂ) (hz : z ∈ B) :
      UpperHalfPlane.ofComplex (z + center) ∈
        ((↑) ⁻¹' ball (center : ℂ) radius : Set ℍ) := by
    change ((UpperHalfPlane.ofComplex (z + center) : ℍ) : ℂ) ∈ ball (center : ℂ) radius
    rw [hVal z hz]
    exact (hPlus z hz).1
  have hInj : InjOn g B := by
    intro z hz w hw hEq
    have he : UpperHalfPlane.ofComplex (z + center) = UpperHalfPlane.ofComplex (w + center) :=
      hChart (hUpMem z hz) (hUpMem w hw) hEq
    exact add_right_cancel ((hVal z hz).symm.trans ((congrArg UpperHalfPlane.coe he).trans (hVal w hw)))
  let e := (hInj.toPartialEquiv g B).symm
  let U : Set ℍ := (↑) ⁻¹' ball (center : ℂ) radius
  have hSource : e.source = OrbitSurface.projection Γ '' U := by
    change g '' B = OrbitSurface.projection Γ '' U
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨UpperHalfPlane.ofComplex (z + center), hUpMem z hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(w : ℂ) - center, ?_, ?_⟩
      · simpa only [B, U, mem_preimage, mem_ball, dist_eq_norm, sub_zero] using hw
      · simp [g, sub_add_cancel, UpperHalfPlane.ofComplex_apply w]
  refine ⟨e, hSource, rfl, fun _ => rfl, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ OrbitSurface.projection Γ '' U := hSource ▸ hx
    obtain ⟨w, hw, rfl⟩ := hx'
    let l := OrbitSurface.localInverse Γ w
    let p := OrbitSurface.projection Γ w
    have hp : p ∈ l.source :=
      (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.apply_self_mem_localInverseAt_source
    have hwEq : l p = w :=
      (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.localInverseAt_apply_self
    have hl : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) l p :=
      (real_contMDiffAt_of_complex (OrbitSurface.analyticAt_localInverse Γ w hp)).of_le le_top
    have hcComplex : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω ((↑) : ℍ → ℂ) :=
      UpperHalfPlane.contMDiff_coe
    have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) ((↑) : ℍ → ℂ) (l p) :=
      (real_contMDiffAt_of_complex (hcComplex (l p))).of_le le_top
    have hShift : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℂ => y - (center : ℂ)) (l p : ℂ) := by
      fun_prop
    have hSmooth : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞)
        (fun y => (l y : ℂ) - center) p :=
      hShift.contMDiffAt.comp p (hc.comp p hl)
    have hLocal : ∀ᶠ y in 𝓝 p, l y ∈ U := by
      have hU : IsOpen U := isOpen_ball.preimage UpperHalfPlane.continuous_coe
      apply hl.continuousAt
      exact hU.mem_nhds (hwEq.symm ▸ hw)
    apply hSmooth.congr_of_eventuallyEq
    filter_upwards [hLocal, l.open_source.mem_nhds hp] with y hy hy'
    have hP : OrbitSurface.projection Γ (l y) = y := by
      simpa only [l, OrbitSurface.localInverse_symm] using l.left_inv hy'
    have hz : (l y : ℂ) - center ∈ B := by
      simpa only [B, U, mem_preimage, mem_ball, dist_eq_norm, sub_zero] using hy
    have he : e.symm ((l y : ℂ) - center) = y := by
      change g ((l y : ℂ) - center) = y
      simpa only [g, sub_add_cancel, UpperHalfPlane.ofComplex_apply] using hP
    exact (congrArg e he).symm.trans (e.right_inv hz)
  · intro z hz
    let w : ℍ := UpperHalfPlane.ofComplex (z + center)
    have hUpper : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (UpperHalfPlane.ofComplex : ℂ → ℍ)
        (z + (center : ℂ)) := UpperHalfPlane.contMDiffAt_ofComplex (hPlus z hz).2
    have h := (OrbitSurface.analytic_projection Γ w).comp (z + (center : ℂ)) hUpper
    have hAdd : ContDiffAt ℂ ω (fun a : ℂ => a + (center : ℂ)) z := by
      fun_prop
    exact (real_contMDiffAt_of_complex (h.comp z hAdd.contMDiffAt)).of_le le_top


/-- Compress an entire smaller lifted disk inside the given injective chart,
by a genuine smooth cut motion supported strictly inside that chart. -/
theorem exists_actual_disk_radial_motion (center : ℍ) (inner outer radius scale : ℝ)
    (hInner : 0 < inner) (hRadii : inner < outer) (hOuter : outer < radius)
    (hHeight : radius < center.im) (hScale : 0 < scale) (hScaleLe : scale ≤ 1)
    (hChart : InjOn (OrbitSurface.projection Γ)
      ((↑) ⁻¹' (ball (center : ℂ) radius) : Set ℍ))
    (hInside : OrbitSurface.projection Γ '' ((↑) ⁻¹' (ball (center : ℂ) radius) : Set ℍ) ⊆
      interior (imageDomain Γ C)) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ OrbitSurface.projection Γ '' ((↑) ⁻¹' (ball (center : ℂ) radius) : Set ℍ) →
        A.map t x = x) ∧
      ∀ (t : unitInterval) (z : ℍ), dist (z : ℂ) (center : ℂ) ≤ inner →
        (A.coverLift (t, z) : ℂ) = (center : ℂ) +
          ((1 - (1 - scale) * Real.smoothTransition t.val : ℝ) : ℂ) * ((z : ℂ) - center) := by
  classical
  obtain ⟨e, hSource, hTarget, hInv, hSmoothChart, hSmoothInvChart⟩ :=
    exists_projected_disk_chart center radius hHeight hChart
  have hOpen : IsOpen e.source := by
    rw [hSource]
    exact (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
      (isOpen_ball.preimage UpperHalfPlane.continuous_coe)
  obtain ⟨Amap, F, K, hStart, hSmooth, hSmoothInv, hKCompact, hKSub, hFix, hFzero, hFSmooth,
      hFshrink, hFinner, hFapply⟩ := exists_chart_radial_motion e hInner hRadii hOuter
    hScale hScaleLe hOpen hTarget hSmoothChart hSmoothInvChart
  let A : CompactCutIsotopy Γ C :=
    ⟨Amap, hStart, hSmooth, hSmoothInv,
      ⟨K, hKCompact, hKSub.trans (hSource ▸ hInside), hFix⟩⟩
  refine ⟨A, ?_, ?_⟩
  · intro t x hx
    apply hFix
    intro hxK
    exact hx ((hSource ▸ hKSub) hxK)
  · intro t z hz
    let w := (z : ℂ) - center
    have hw : ‖w‖ ≤ inner := by simpa only [w, dist_eq_norm] using hz
    have hz' : z ∈ ((↑) ⁻¹' (ball (center : ℂ) radius) : Set ℍ) :=
      mem_ball.mpr (hz.trans_lt ((hRadii.trans hOuter)))
    have hx : OrbitSurface.projection Γ z ∈ e.source :=
      hSource.symm ▸ mem_image_of_mem _ hz'
    have hZtarget : w ∈ e.target := by
      rw [hTarget, mem_ball, dist_zero_right]
      exact hw.trans_lt (hRadii.trans hOuter)
    have hez : e.symm w = OrbitSurface.projection Γ z := by
      simp [hInv, w, sub_add_cancel, UpperHalfPlane.ofComplex_apply z]
    have hProjE : e (OrbitSurface.projection Γ z) = w := by
      rw [← hez, e.right_inv hZtarget]
    let path (u : unitInterval) := UpperHalfPlane.ofComplex (F u.val w + center)
    have hPathIm (u : unitInterval) : 0 < (F u.val w + (center : ℂ)).im := by
      rw [Complex.add_im]
      change 0 < (F u.val w).im + center.im
      have hIm := (abs_le.mp (Complex.abs_im_le_norm (F u.val w))).1
      have hRad := (hFshrink u.val w).trans hw
      linarith only [hIm, hRad, hRadii, hOuter, hHeight]
    have hPathValue (u : unitInterval) : ((path u : ℍ) : ℂ) = F u.val w + center :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hPathIm u))
    have hPath : Continuous path := by
      apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      have hc : Continuous (fun u : unitInterval => F u.val w + (center : ℂ)) :=
        (hFSmooth.continuous.comp (continuous_subtype_val.prodMk
          (continuous_const : Continuous (fun _ : unitInterval => w)))).add
          (continuous_const : Continuous (fun _ : unitInterval => (center : ℂ)))
      exact hc.congr (fun u => (hPathValue u).symm)
    have hPath0 : path 0 = z := by
      apply UpperHalfPlane.ext
      change (UpperHalfPlane.ofComplex (F 0 w + center) : ℂ) = (z : ℂ)
      simp only [hFzero, Homeomorph.refl_apply, id_eq, w, sub_add_cancel,
        UpperHalfPlane.ofComplex_apply]
    have hPathProjected : OrbitSurface.projection Γ ∘ (fun u : unitInterval => A.coverLift (u, z)) =
        OrbitSurface.projection Γ ∘ path := by
      funext u
      rw [Function.comp_apply, Function.comp_apply, A.coverLift_projected]
      change Amap u.val (OrbitSurface.projection Γ z) = _
      rw [hFapply u.val _ hx, hProjE, hInv]
    have hEq : (fun u : unitInterval => A.coverLift (u, z)) = path :=
      (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
        (A.coverLift.continuous.comp (continuous_id.prodMk continuous_const)) hPath hPathProjected 0
        ((A.coverLift_zero _).trans hPath0.symm)
    rw [congrFun hEq t]
    rw [hPathValue t, hFinner t.val w hw, Complex.real_smul]
    exact add_comm _ _



/-- One exact disk compression for any compact periodic family in the
given chart. All paths are the same homothety in the same original lift. -/
theorem exists_ambient_disk_compression_interior
    (center : ℍ) (radius scale : ℝ) (hRadius : 0 < radius)
    (hHeight : radius < center.im) (hScale : 0 < scale) (hScaleLe : scale ≤ 1)
    (hChart : InjOn (OrbitSurface.projection Γ)
      ((↑) ⁻¹' (ball (center : ℂ) radius) : Set ℍ))
    (hInside : OrbitSurface.projection Γ '' ((↑) ⁻¹' (ball (center : ℂ) radius) : Set ℍ) ⊆
      interior (imageDomain Γ C))
    {n : ℕ} (q : Fin n → C(ℝ, ℍ)) (hPeriod : ∀ i, Function.Periodic (q i) 1)
    (hDisk : ∀ i s, (q i s : ℂ) ∈ ball (center : ℂ) radius) :
    ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ OrbitSurface.projection Γ '' ((↑) ⁻¹' (ball (center : ℂ) radius) : Set ℍ) →
        A.map t x = x) ∧
      ∀ (i : Fin n) (t : unitInterval) (s : ℝ),
        (A.coverLift (t, q i s) : ℂ) = (center : ℂ) +
          ((1 - (1 - scale) * Real.smoothTransition t.val : ℝ) : ℂ) *
            ((q i s : ℂ) - center) := by
  let trace (i : Fin n) := (fun s : ℝ => (q i s : ℂ)) '' Icc (0 : ℝ) 1
  let K := {(center : ℂ)} ∪ ⋃ i, trace i
  have hK : IsCompact K := isCompact_singleton.union (isCompact_iUnion fun i =>
    isCompact_Icc.image (UpperHalfPlane.continuous_coe.comp (q i).continuous))
  have hKball : K ⊆ ball (center : ℂ) radius := by
    rintro z (hz | hz)
    · simpa only [mem_singleton_iff.mp hz] using mem_ball_self (x := (center : ℂ)) hRadius
    · obtain ⟨i, s, _, rfl⟩ := mem_iUnion.mp hz
      exact hDisk i s
  have hCenter : (center : ℂ) ∈ K := Or.inl rfl
  have hDist : Continuous fun z : ℂ => dist z (center : ℂ) :=
    continuous_id.dist continuous_const
  obtain ⟨z, hz, hMax⟩ := hK.exists_isMaxOn ⟨_, hCenter⟩ hDist.continuousOn
  have hDz := mem_ball.mp (hKball hz)
  let inner := (dist z (center : ℂ) + radius) / 2
  let outer := (inner + radius) / 2
  have hInner : 0 < inner := by dsimp [inner]; linarith [dist_nonneg (x := z) (y := (center : ℂ))]
  have hInnerRadius : inner < radius := by dsimp [inner]; linarith
  have hInnerOuter : inner < outer := by dsimp only [outer]; linarith
  have hOuterRadius : outer < radius := by dsimp only [outer]; linarith
  obtain ⟨A, hFix, hMotion⟩ := exists_actual_disk_radial_motion center inner outer radius scale
    hInner hInnerOuter hOuterRadius hHeight hScale hScaleLe hChart hInside
  refine ⟨A, hFix, fun i t s => hMotion t (q i s) ?_⟩
  have hFract : q i (Int.fract s) = q i s := by
    simpa only [Int.fract, mul_one] using (hPeriod i).sub_int_mul_eq (⌊s⌋) (x := s)
  have hMemq : (q i s : ℂ) ∈ K := Or.inr (mem_iUnion.mpr
    ⟨i, Int.fract s, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, congrArg UpperHalfPlane.coe hFract⟩)
  have hd := (isMaxOn_iff.mp hMax) _ hMemq
  dsimp only [inner]
  linarith


/-- The successive contractions of a disk family have nested closed
supports whose intersection is precisely the projected center. Each
motion takes the previous actual lifted curve to the next one. -/
theorem exists_ambient_disk_compression_sequence_explicit
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (center : ℍ) (radius chartRadius : ℝ) (hRadius : 0 < radius)
    (hChartRadius : radius < chartRadius) (hHeight : radius < center.im)
    (hChart : InjOn (OrbitSurface.projection Γ)
      ((↑) ⁻¹' (ball (center : ℂ) chartRadius) : Set ℍ))
    (hInside : OrbitSurface.projection Γ '' ((↑) ⁻¹' (ball (center : ℂ) chartRadius) : Set ℍ) ⊆
      interior (imageDomain Γ C))
    (u : ℕ → Icc (0 : ℝ) 1) (hPositive : ∀ k, 0 < (u k).val)
    (hAnti : Antitone fun k => (u k).val) (hZero : Tendsto (fun k => (u k).val) atTop (𝓝 0))
    {n : ℕ} (q : Fin n → C(ℝ, ℍ))
    (hPeriod : ∀ i, Function.Periodic (q i) 1)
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
  let R (k : ℕ) := (u k).val * radius
  let U (k : ℕ) : Set ℍ := (↑) ⁻¹' ball (center : ℂ) (R k)
  let V (k : ℕ) : Set ℍ := (↑) ⁻¹' closedBall (center : ℂ) (R k)
  let p := OrbitSurface.projection Γ
  have hR (k : ℕ) : 0 < R k := mul_pos (hPositive k) hRadius
  have hRle (k : ℕ) : R k ≤ radius :=
    mul_le_of_le_one_left hRadius.le (u k).property.2
  have hVChart (k : ℕ) : V k ⊆ (↑) ⁻¹' ball (center : ℂ) chartRadius :=
    fun _ hx => Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt
      ((hRle k).trans_lt hChartRadius))
  let w (k : ℕ) (i : Fin n) (s : ℝ) :=
    (center : ℂ) + ((u k).val : ℂ) * ((q i s : ℂ) - center)
  have hIm (k : ℕ) (i : Fin n) (s : ℝ) : 0 < (w k i s).im := by
    have ha := mul_pos (hPositive k) (q i s).im_pos
    have hb := mul_nonneg (sub_nonneg.mpr (u k).property.2) center.im_pos.le
    simp only [w, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im, zero_mul]
    change 0 < center.im + ((u k).val * ((q i s).im - center.im) + 0)
    linarith only [ha, hb]
  have hw (k : ℕ) (i : Fin n) : Continuous (w k i) :=
    continuous_const.add (continuous_const.mul
      ((UpperHalfPlane.continuous_coe.comp (q i).continuous).sub continuous_const))
  let Q (k : ℕ) (i : Fin n) : C(ℝ, ℍ) :=
    ⟨fun s => ⟨w k i s, hIm k i s⟩, UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
      (hw k i)⟩
  have hQeq (k : ℕ) (i : Fin n) (s : ℝ) : (Q k i s : ℂ) = w k i s := rfl
  have hQU (k : ℕ) (i : Fin n) (s : ℝ) : Q k i s ∈ U k := by
    change dist (w k i s) (center : ℂ) < R k
    rw [dist_eq_norm, show w k i s - (center : ℂ) =
      ((u k).val : ℂ) * ((q i s : ℂ) - center) by dsimp [w]; abel,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hPositive k)]
    have hLt := Metric.mem_ball.mp (hDisk i s)
    rw [dist_eq_norm] at hLt
    exact mul_lt_mul_of_pos_left hLt (hPositive k)
  have hActions (k : ℕ) : ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ p '' V k → A.map t x = x) ∧
      (∀ (i : Fin n) (s : ℝ), A.coverLift (1, Q k i s) = Q (k + 1) i s) := by
    have hUV : U k ⊆ V k := fun _ hx => ball_subset_closedBall hx
    let a := (u (k + 1)).val / (u k).val
    have ha : 0 < a := div_pos (hPositive _) (hPositive _)
    have haOne : a ≤ 1 := (div_le_one (hPositive _)).mpr (hAnti (Nat.le_succ k))
    have hQperiod (i : Fin n) : Function.Periodic (Q k i) 1 := by
      intro s
      apply UpperHalfPlane.ext
      simp only [hQeq, w, hPeriod i s]
    obtain ⟨A, hFix, hEnd⟩ := exists_ambient_disk_compression_interior center (R k) a (hR k)
      ((hRle k).trans_lt hHeight) ha haOne (hChart.mono (hUV.trans (hVChart k)))
      ((image_mono hUV).trans ((image_mono (hVChart k)).trans hInside))
      (Q k) hQperiod (fun i s => hQU k i s)
    refine ⟨A, fun t x hn => hFix t x (fun hx => hn (image_mono hUV hx)), ?_⟩
    intro i s
    apply UpperHalfPlane.ext
    have ha' : (a : ℂ) * ((u k).val : ℂ) = ((u (k + 1)).val : ℂ) := by
      exact_mod_cast div_mul_cancel₀ (u (k + 1)).val (hPositive k).ne'
    have hClock : Real.smoothTransition ((1 : unitInterval) : ℝ) = 1 := Real.smoothTransition.one
    rw [hEnd i 1 s, hQeq, hQeq, hClock, show 1 - (1 - a) * 1 = a by ring]
    calc
      _ = (center : ℂ) + ((a : ℂ) * ((u k).val : ℂ)) * ((q i s : ℂ) - center) := by
        dsimp only [w]
        ring
      _ = _ := by rw [ha']
  choose A hFix hEnd using hActions
  refine ⟨Q, A, hQeq, ?_, ?_, ?_, ?_, hFix, hEnd⟩
  · intro k
    have hCompact : IsCompact (V k) := by
      apply UpperHalfPlane.isEmbedding_coe.isCompact_iff.mpr
      rw [image_preimage_eq_of_subset]
      · exact isCompact_closedBall _ _
      · intro z hz
        have hb : |z.im - center.im| ≤ dist z (center : ℂ) := by
          rw [dist_eq_norm]
          exact Complex.abs_im_le_norm (z - (center : ℂ))
        have hh := (abs_le.mp (hb.trans (Metric.mem_closedBall.mp hz))).1
        exact ⟨⟨z, by linarith [hRle k]⟩, rfl⟩
    exact (hCompact.image (OrbitSurface.continuous_projection Γ)).isClosed
  · exact fun a b hab => image_mono (preimage_mono
      (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (hAnti hab) hRadius.le)))
  · ext x
    constructor
    · intro hx
      obtain ⟨z, hz, rfl⟩ := mem_iInter.mp hx 0
      have hzAll (k : ℕ) : z ∈ V k := by
        obtain ⟨y, hy, hp⟩ := mem_iInter.mp hx k
        rwa [← hChart (hVChart k hy) (hVChart 0 hz) hp]
      have hRzero : Tendsto R atTop (𝓝 0) := by simpa [R] using hZero.mul_const radius
      have hzlim : dist (z : ℂ) (center : ℂ) ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hRzero
          (Eventually.of_forall fun k => Metric.mem_closedBall.mp (hzAll k))
      have hzc : z = center := UpperHalfPlane.ext (dist_le_zero.mp hzlim)
      simp [hzc]
    · intro hx
      rcases mem_singleton_iff.mp hx with rfl
      exact mem_iInter.mpr fun k => ⟨center, mem_closedBall_self (hR k).le, rfl⟩
  · intro k i s
    exact mem_image_of_mem _ (ball_subset_closedBall (hQU k i s))


end WP.Spectral.RelativeGeodesic
