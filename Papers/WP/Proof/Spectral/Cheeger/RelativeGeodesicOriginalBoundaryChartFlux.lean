import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalClosedSideFluxAtlas
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalGraphBoundaryReparametrization
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalContourFluxIntegral
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalFluxLinearChart

/-! The weighted graph flux of one boundary chart is the weighted
flux in the whole written original contour parameter. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Function MeasureTheory Set
open scoped ContDiff Interval MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
local notation "π" => OrbitSurface.projection Γ
local notation "φ" => (π ∘ originalLogHeightChart.symm)

/-- A deck shift does not change the weighted flux read in the original
parameter of any lifted contour. -/
theorem weightedOriginalContourFlux_deck_shift
    (L : C(ℝ × (ℝ × ℝ),ℍ)) (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (hDeck : ∀ (a : Γ) t z, L (t,originalLogHeightChart (a • z)) =
      a • L (t,originalLogHeightChart z))
    (a : Γ) (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun s => (q s : ℂ)))
    (w : OrbitSurface Γ → ℝ) (t : ℝ) :
    weightedOriginalContourFlux L (fun t => a • q t) w t = weightedOriginalContourFlux L q w t := by
  let p (s : ℝ) := originalLogHeightChart (q s)
  let M := originalLogHeightFrame (a : SL(2, ℝ))
  have hp := contDiff_originalLogHeightChart_comp q hq
  have hM := contDiff_originalLogHeightFrame (a : SL(2, ℝ))
  have hEq : (fun s => originalLogHeightChart (a • q s)) = M ∘ p := by
    funext s
    change originalLogHeightChart (a • q s) =
      originalLogHeightChart ((a : SL(2, ℝ)) • originalLogHeightChart.symm (originalLogHeightChart (q s)))
    rw [originalLogHeightChart.symm_apply_apply]
    rfl
  have hDer := ((hM.differentiable (by simp) (p t)).hasFDerivAt.comp_hasDerivAt t
    (hp.differentiable (by simp) t).hasDerivAt).deriv
  unfold weightedOriginalContourFlux
  rw [OrbitSurface.projection_smul Γ a,hEq]
  change w (π (q t)) * integratedPoincareFlux _ _ (deriv (M ∘ p) t) (M (p t)) =
    w (π (q t)) * integratedPoincareFlux _ _ (deriv p t) (p t)
  rw [hDer]
  exact congrArg (fun z => w (π (q t)) * z)
    (integrated_poincare_flux_actual_deck_covariance L hL hDeck a (p t) (deriv p t))

/-- On the actual single lifted boundary chart, the full graph flux
equals the positively or negatively read original contour flux. The
quotient weight singles out its exact short written arc. -/
theorem OriginalClosedSideBoundaryChart.weighted_graph_flux_in_original_contour
    {n : ℕ} {f : Fin n → ClosedLoop (Space Γ C)} {q : Fin n → ℝ → ℍ}
    {D S : Set (ℝ × ℝ)} (c : OriginalClosedSideBoundaryChart f q D S)
    (hSimple : (f c.component).Simple)
    (hq : ContDiff ℝ ∞ (fun s => (q c.component s : ℂ)))
    (hqProj : ∀ s : unitInterval, π (q c.component s.val) = ((f c.component).map s).val)
    (δ : Γ) (hqDeck : ∀ s, q c.component (s+1) = δ • q c.component s)
    (L : C(ℝ × (ℝ × ℝ),ℍ)) (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (hDeck : ∀ (a : Γ) t z, L (t,originalLogHeightChart (a • z)) =
      a • L (t,originalLogHeightChart z))
    (w : OrbitSurface Γ → ℝ) (hw : Continuous w) (hwS : support w ⊆ φ '' S)
    (W : ℝ × ℝ → ℝ) (hW : Continuous W) (hWS : support W ⊆ S)
    (hWlocal : ∀ p ∈ S, W p = w (φ p)) :
    let e := c.coordinates
    let g := c.graph
    let θ (s : ℝ) := (e (originalLogHeightChart (c.shift • q c.component s))).1
    let T (p : ℝ × (ℝ × ℝ)) := (p.1,e.symm p.2)
    let x (p : ℝ × (ℝ × ℝ)) := (L p).re
    let y (p : ℝ × (ℝ × ℝ)) := (L p).im
    let A := integratedPoincareFlux (x ∘ T) (y ∘ T) (1,0)
    let B := integratedPoincareFlux (x ∘ T) (y ∘ T) (0,1)
    (∫ u : ℝ, W (e.symm (u,g u)) * (A (u,g u) + deriv g u * B (u,g u))) =
      (if θ c.first ≤ θ c.last then 1 else -1 : ℝ) *
        ∫ t in (0 : ℝ)..1, weightedOriginalContourFlux L (q c.component) w t := by
  let i := c.component
  let e := c.coordinates
  let g := c.graph
  let p (s : ℝ) := originalLogHeightChart (c.shift • q i s)
  let r (s : ℝ) := e (p s)
  let θ (s : ℝ) := (r s).1
  let T (z : ℝ × (ℝ × ℝ)) := (z.1,e.symm z.2)
  let x (z : ℝ × (ℝ × ℝ)) := (L z).re
  let y (z : ℝ × (ℝ × ℝ)) := (L z).im
  let X := x ∘ T
  let Y := y ∘ T
  let A := integratedPoincareFlux X Y (1,0)
  let B := integratedPoincareFlux X Y (0,1)
  let W' := W ∘ e.symm
  let F := weightedOriginalContourFlux L (q i) w
  have hq' : ContDiff ℝ ∞ (fun s => ((c.shift • q i s : ℍ) : ℂ)) :=
    contDiff_iff_contDiffAt.mpr fun s =>
      contDiffAt_moebius_curve (c.shift : SL(2, ℝ)) (hq.contDiffAt (x := s))
  have hp : ContDiff ℝ ∞ p := contDiff_originalLogHeightChart_comp _ hq'
  have hr : ContDiff ℝ 1 r := (e.contDiff.comp hp).of_le (by simp)
  have hθ : ContDiff ℝ 1 θ := contDiff_fst.comp hr
  have hag : ContDiff ℝ 1 g := c.graph_smooth.of_le (by simp)
  have hab : c.first < c.last := c.center_in_arc.1.trans c.center_in_arc.2
  have hT : ContDiff ℝ 1 T := contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)
  have hx₁ : ContDiff ℝ 1 x := (Complex.reCLM.contDiff.comp hL).of_le (by simp)
  have hy₁ : ContDiff ℝ 1 y := (Complex.imCLM.contDiff.comp hL).of_le (by simp)
  have hX : ContDiff ℝ 1 X := hx₁.comp hT
  have hY : ContDiff ℝ 1 Y := hy₁.comp hT
  have hx₂ : ContDiff ℝ 2 x := (Complex.reCLM.contDiff.comp hL).of_le (by simp)
  have hy₂ : ContDiff ℝ 2 y := (Complex.imCLM.contDiff.comp hL).of_le (by simp)
  have hT₂ : ContDiff ℝ 2 T := contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)
  have hYPos (p : ℝ × (ℝ × ℝ)) : Y p ≠ 0 := (L (T p)).im_ne_zero
  obtain ⟨hSmoothAB,_⟩ := integrated_poincare_flux_area_change X Y (hx₂.comp hT₂) (hy₂.comp hT₂) hYPos
  have hSupp (u : ℝ) (hu : u ∉ uIcc (θ c.first) (θ c.last)) : W' (u,g u) = 0 := by
    by_contra h
    have hP : e.symm (u,g u) ∈ S := hWS h
    have hr := c.horizontal_range _ hP
    rw [e.apply_symm_apply] at hr
    exact hu hr
  have hChange := oriented_graph_flux_eq_original_parameter_integral g θ hag hθ r hr c.first c.last hab
    (fun t ht => Prod.ext rfl (c.curve_graph t ht)) A B W'
    (hSmoothAB _).continuous (hSmoothAB _).continuous (hW.comp e.symm.continuous) hSupp
  let P := π ∘ q i
  have hPer : Periodic P 1 := by
    intro t
    change π (q i (t+1)) = π (q i t)
    rw [hqDeck]
    exact OrbitSurface.projection_smul Γ δ _
  let f₀ : ClosedLoop (OrbitSurface Γ) :=
    ⟨⟨Subtype.val ∘ (f i).map,continuous_subtype_val.comp (f i).map.continuous⟩,
      congrArg Subtype.val (f i).closed⟩
  have hf₀ : f₀.Simple := fun _ h₁ _ h₂ h => hSimple h₁ h₂ (Subtype.ext h)
  have hTrace (t : ℝ) : P t ∈ Subtype.val '' (f i).trace := by
    obtain ⟨s,hs,hEq⟩ := hPer.exists_mem_Ico₀ zero_lt_one t
    let s' : unitInterval := ⟨s,hs.1,hs.2.le⟩
    exact ⟨(f i).map s',⟨s',rfl⟩,(hqProj s').symm.trans hEq.symm⟩
  have hpProj (t : ℝ) : φ (p t) = P t := by
    change π (originalLogHeightChart.symm (originalLogHeightChart (c.shift • q i t))) = π (q i t)
    rw [originalLogHeightChart.symm_apply_apply]
    exact OrbitSurface.projection_smul Γ c.shift _
  have hFiber (s t : ℝ) (hEq : P s = P t) : ∃ k : ℤ, s-t = k :=
    original_simple_periodic_loop_parameter_difference hf₀ P hPer hqProj hEq
  have hGetArc (t : ℝ) (h : w (P t) ≠ 0) :
      ∃ s ∈ Ioo c.first c.last, P s = P t := by
    obtain ⟨z,hz,hEq⟩ := hwS h
    obtain ⟨s,hs,hsZ⟩ := c.trace_from_arc z hz (hEq.symm ▸ hTrace t)
    have h := congrArg φ hsZ
    change φ (p s) = φ z at h
    exact ⟨s,hs,(hpProj s).symm.trans (h.trans hEq)⟩
  have hWarc (t : ℝ) (ht : t ∈ Icc c.first c.last) : W (p t) = w (P t) := by
    by_cases hs : p t ∈ S
    · rw [hWlocal _ hs,hpProj]
    · have h0 : W (p t) = 0 := notMem_support.mp fun h => hs (hWS h)
      have h1 : w (P t) = 0 := by
        by_contra hn
        obtain ⟨z,hz,he⟩ := hwS hn
        obtain ⟨s,hs',hsZ⟩ := c.trace_from_arc z hz (he.symm ▸ hTrace t)
        have h := congrArg φ hsZ
        change φ (p s) = φ z at h
        obtain ⟨k,hk⟩ := hFiber s t ((hpProj s).symm.trans (h.trans he))
        have hkl : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith [c.arc_short,hs'.1,ht.2,hk])
        have hkr : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < (1 : ℝ) by linarith [c.arc_short,hs'.2,ht.1,hk])
        have hk0 : k = 0 := by omega
        rw [hk0,Int.cast_zero,sub_eq_zero] at hk
        have hsM : p s ∈ S := by
          change originalLogHeightChart (c.shift • q i s) ∈ S
          rwa [hsZ]
        exact hs (hk ▸ hsM)
      rw [h0,h1]
  have hAway (t : ℝ) (ht : t ∈ Ioc c.last (c.first+1)) : F t = 0 := by
    by_cases hn : w (P t) = 0
    · exact show w (P t) * _ = 0 from by rw [hn,zero_mul]
    · obtain ⟨s,hs,hEq⟩ := hGetArc t hn
      obtain ⟨j,hj⟩ := hFiber t s hEq.symm
      have hj0 : (0 : ℤ) < j := by exact_mod_cast (show (0 : ℝ) < (j : ℝ) by linarith [ht.1,hs.2,hj])
      have hj1 : j < (1 : ℤ) := by exact_mod_cast (show (j : ℝ) < (1 : ℝ) by linarith [ht.2,hs.1,hj])
      omega
  have hArcIntegrand (t : ℝ) (ht : t ∈ uIcc c.first c.last) :
      W' (r t) * ((deriv r t).1 * A (r t) + (deriv r t).2 * B (r t)) = F t := by
    have ht' : t ∈ Icc c.first c.last := by simpa only [uIcc_of_le hab.le] using ht
    have hRD : deriv r t = e (deriv p t) :=
      (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hp.differentiable (by simp) t).hasDerivAt).deriv
    obtain ⟨β,hβ⟩ := integrated_poincare_flux_is_continuous_linear X Y hX hY hYPos (r t)
    have hv : (deriv r t).1 * A (r t) + (deriv r t).2 * B (r t) =
        integratedPoincareFlux X Y (deriv r t) (r t) := by
      change (deriv r t).1 * integratedPoincareFlux X Y (1,0) (r t) +
        (deriv r t).2 * integratedPoincareFlux X Y (0,1) (r t) = _
      simp only [← hβ]
      rw [← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add]
      congr 1
      ext <;> simp
    have hTFlux := integrated_poincare_flux_linear_chart e.symm.toContinuousLinearMap x y
      (hx₁.differentiable one_ne_zero) (hy₁.differentiable one_ne_zero) (r t) (deriv r t)
    change integratedPoincareFlux X Y (deriv r t) (r t) =
      integratedPoincareFlux x y (e.symm (deriv r t)) (e.symm (r t)) at hTFlux
    rw [hv,hTFlux,hRD]
    change W (e.symm (e (p t))) *
      integratedPoincareFlux x y (e.symm (e (deriv p t))) (e.symm (e (p t))) = F t
    simp only [e.symm_apply_apply,hWarc t ht']
    have h := weightedOriginalContourFlux_deck_shift L hL hDeck c.shift (q i) hq w t
    unfold weightedOriginalContourFlux at h
    rw [OrbitSurface.projection_smul Γ c.shift] at h
    exact h
  have hArcI := integral_periodic_original_flux_from_one_arc F
    (continuous_weightedOriginalContourFlux L hL (q i) hq w hw)
    (weightedOriginalContourFlux_periodic L hL hDeck (q i) hq δ hqDeck w)
    c.first c.last (by linarith [c.arc_short]) hAway
  have hInt := intervalIntegral.integral_congr (μ := (volume : Measure ℝ)) hArcIntegrand
  rw [hInt,← hArcI] at hChange
  exact hChange

end WP.Spectral.RelativeGeodesic
