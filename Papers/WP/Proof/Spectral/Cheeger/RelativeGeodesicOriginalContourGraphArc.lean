import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalContourGraphSheet
import Mathlib.Analysis.Calculus.MeanValue

/-! A narrowed original chart comes from one short parameter arc.
Its horizontal graph coordinate is strictly monotone with the actual
written derivative, even when the arc crosses the written seam. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open Filter Function Set Metric
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- Shrink an original graph sheet so the supported boundary arc is
contained in one strict monotonicity interval of the written parameter.
The interval has length less than one period. -/
theorem original_contour_graph_sheet_selects_one_parameter_arc
    (f : ClosedLoop (Space Γ C)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun s => (q s : ℂ)))
    (hProject : ∀ s : unitInterval, OrbitSurface.projection Γ (q s.val) = (f.map s).val)
    (hPeriodic : Function.Periodic (OrbitSurface.projection Γ ∘ q) 1)
    (t : ℝ) (hRegular : deriv (fun s => (q s : ℂ)) t ≠ 0)
    (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (g inv : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (U : Set ℍ) (hU : IsOpen U) (htU : q t ∈ U)
    (hUinj : InjOn (OrbitSurface.projection Γ) U)
    (hInv : ContinuousAt inv ((e (originalLogHeightChart (q t))).1))
    (hInvT : inv ((e (originalLogHeightChart (q t))).1) = t)
    (hGraph : ∀ᶠ s in 𝓝 t,
      (e (originalLogHeightChart (q s))).2 = g (e (originalLogHeightChart (q s))).1)
    (hRight : ∀ᶠ u in 𝓝 ((e (originalLogHeightChart (q t))).1),
      (e (originalLogHeightChart (q (inv u)))).1 = u) :
    let θ (s : ℝ) := (e (originalLogHeightChart (q s))).1
    let p := OrbitSurface.projection Γ ∘ q
    ∃ (a b : ℝ) (W : Set ℍ), a < t ∧ t < b ∧ b-a < 1 ∧
      IsOpen W ∧ q t ∈ W ∧ W ⊆ U ∧
      (∀ s ∈ Icc a b, e (originalLogHeightChart (q s)) = (θ s,g (θ s))) ∧
      ((0 < deriv θ t ∧ StrictMonoOn θ (Icc a b)) ∨
        (deriv θ t < 0 ∧ StrictAntiOn θ (Icc a b))) ∧
      (∀ z ∈ W, (e (originalLogHeightChart z)).1 ∈ uIcc (θ a) (θ b)) ∧
      ∀ z ∈ W, OrbitSurface.projection Γ z ∈ Subtype.val '' f.trace →
        ∃ s ∈ Ioo a b, q s = z := by
  let L (s : ℝ) := originalLogHeightChart (q s)
  let θ (s : ℝ) := (e (L s)).1
  let v (s : ℝ) := (e (L s)).2
  let π := OrbitSurface.projection Γ
  let p := π ∘ q
  let E₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp e.toContinuousLinearMap
  let E₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp e.toContinuousLinearMap
  have hL := contDiff_originalLogHeightChart_comp q hq
  have hθ : ContDiff ℝ ∞ θ := E₁.contDiff.comp hL
  have hv : ContDiff ℝ ∞ v := E₂.contDiff.comp hL
  have hθD : deriv θ t = (e (deriv L t)).1 :=
    (E₁.hasFDerivAt.comp_hasDerivAt t (hL.differentiable (by simp) t).hasDerivAt).deriv
  have hvD : deriv v t = (e (deriv L t)).2 :=
    (E₂.hasFDerivAt.comp_hasDerivAt t (hL.differentiable (by simp) t).hasDerivAt).deriv
  have hSlope : deriv v t = deriv g (θ t) * deriv θ t := by
    have hD := ((hg.differentiable (by simp) (θ t)).hasDerivAt.comp t
      (hθ.differentiable (by simp) t).hasDerivAt)
    exact (hD.congr_of_eventuallyEq hGraph).deriv
  have hT : deriv θ t ≠ 0 := by
    intro ht
    have hv0 : deriv v t = 0 := by rw [hSlope,ht,mul_zero]
    have he : e (deriv L t) = 0 := Prod.ext (hθD.symm.trans ht) (hvD.symm.trans hv0)
    exact original_log_height_derivative_ne_zero q hq t hRegular (e.injective (he.trans e.map_zero.symm))
  have hCd : Continuous (deriv θ) := (hθ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuous_deriv_one
  have hLocalSign : ∀ᶠ s in 𝓝 t, (0 < deriv θ t ∧ 0 < deriv θ s) ∨
      (deriv θ t < 0 ∧ deriv θ s < 0) := by
    rcases hT.lt_or_gt with ht | ht
    · filter_upwards [hCd.continuousAt (gt_mem_nhds ht)] with s hs
      exact Or.inr ⟨ht,hs⟩
    · filter_upwards [hCd.continuousAt (lt_mem_nhds ht)] with s hs
      exact Or.inl ⟨ht,hs⟩
  have hqc : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  have hpc : Continuous p := (OrbitSurface.continuous_projection Γ).comp hqc
  have hNear : ∀ᶠ s in 𝓝 t, (v s = g (θ s) ∧ q s ∈ U) ∧
      ((0 < deriv θ t ∧ 0 < deriv θ s) ∨ (deriv θ t < 0 ∧ deriv θ s < 0)) :=
    (hGraph.and (hqc.continuousAt (hU.mem_nhds htU))).and hLocalSign
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hNear
  let R := min (r/2) (1/4 : ℝ)
  let a := t-R
  let b := t+R
  have hR : 0 < R := lt_min (half_pos hr) (by norm_num)
  have hat : a < t := sub_lt_self _ hR
  have htb : t < b := lt_add_of_pos_right _ hR
  have hab : a < b := hat.trans htb
  have hLen : b-a < 1 := by
    have hr' : R ≤ 1/4 := min_le_right _ _
    change (t+R)-(t-R) < 1
    linarith
  have hI : Icc a b ⊆ Metric.ball t r := by
    rw [Real.ball_eq_Ioo]
    intro s hs
    have hr' : R ≤ r/2 := min_le_left _ _
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hData (s : ℝ) (hs : s ∈ Icc a b) :
      (v s = g (θ s) ∧ q s ∈ U) ∧
      ((0 < deriv θ t ∧ 0 < deriv θ s) ∨ (deriv θ t < 0 ∧ deriv θ s < 0)) :=
    hBall (hI hs)
  have hMono : (0 < deriv θ t ∧ StrictMonoOn θ (Icc a b)) ∨
      (deriv θ t < 0 ∧ StrictAntiOn θ (Icc a b)) := by
    rcases hT.lt_or_gt with ht | ht
    · refine Or.inr ⟨ht,strictAntiOn_of_deriv_neg (convex_Icc a b) hθ.continuous.continuousOn ?_⟩
      intro s hs
      rcases (hData s (interior_subset hs)).2 with h | h
      · exact (not_lt_of_ge ht.le h.1).elim
      · exact h.2
    · refine Or.inl ⟨ht,strictMonoOn_of_deriv_pos (convex_Icc a b) hθ.continuous.continuousOn ?_⟩
      intro s hs
      rcases (hData s (interior_subset hs)).2 with h | h
      · exact h.2
      · exact (not_lt_of_ge ht.le h.1).elim
  let V := Ioo a b
  let f₀ : ClosedLoop (OrbitSurface Γ) :=
    ⟨⟨Subtype.val ∘ f.map,continuous_subtype_val.comp f.map.continuous⟩,congrArg Subtype.val f.closed⟩
  have hf₀ : f₀.Simple := fun _ h₁ _ h₂ h => hf h₁ h₂ (Subtype.ext h)
  have hTrace : f₀.trace = Subtype.val '' f.trace := by
    change range ((Subtype.val : Space Γ C → OrbitSurface Γ) ∘ f.map) = _
    exact range_comp _ _
  obtain ⟨O,hO,htO,hOTrace⟩ := original_simple_loop_trace_from_local_parameters f₀ hf₀
    p hPeriodic hpc hProject t V isOpen_Ioo ⟨hat,htb⟩
  have hInvV : ∀ᶠ u in 𝓝 (θ t), inv u ∈ V :=
    hInv (isOpen_Ioo.mem_nhds (show inv (θ t) ∈ V from hInvT.symm ▸ (show t ∈ V from ⟨hat,htb⟩)))
  obtain ⟨J,hJ,hJO,htJ⟩ := _root_.mem_nhds_iff.mp (hRight.and hInvV)
  let c (z : ℍ) := (e (originalLogHeightChart z)).1
  let W := (U ∩ π ⁻¹' O) ∩ c ⁻¹' J
  have hW : IsOpen W := (hU.inter (hO.preimage (OrbitSurface.continuous_projection Γ))).inter
    (hJO.preimage (continuous_fst.comp (e.continuous.comp originalLogHeightChart.continuous)))
  have hWU : W ⊆ U := inter_subset_left.trans inter_subset_left
  have htW : q t ∈ W := ⟨⟨htU,htO⟩,htJ⟩
  refine ⟨a,b,W,hat,htb,hLen,hW,htW,hWU,fun s hs => Prod.ext rfl (hData s hs).1.1,hMono,?_,?_⟩
  · intro z hz
    have h := hJ hz.2
    change c z ∈ uIcc (θ a) (θ b)
    have hIn : inv (c z) ∈ Icc a b := Ioo_subset_Icc_self h.2
    rw [← h.1]
    rcases hMono with ⟨_,hM⟩ | ⟨_,hM⟩
    · rw [uIcc_of_le (hM.monotoneOn ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab.le)]
      exact ⟨hM.monotoneOn ⟨le_rfl,hab.le⟩ hIn hIn.1,hM.monotoneOn hIn ⟨hab.le,le_rfl⟩ hIn.2⟩
    · rw [uIcc_of_ge (hM.antitoneOn ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩ hab.le)]
      exact ⟨hM.antitoneOn hIn ⟨hab.le,le_rfl⟩ hIn.2,hM.antitoneOn ⟨le_rfl,hab.le⟩ hIn hIn.1⟩
  · intro z hz h
    have h' : π z ∈ p '' V ∩ O := hOTrace ▸ ⟨hTrace.symm ▸ h,hz.1.2⟩
    obtain ⟨s,hs,he⟩ := h'.1
    exact ⟨s,hs,hUinj (hData s (Ioo_subset_Icc_self hs)).1.2 (hWU hz) he⟩

end WP.Spectral.RelativeGeodesic
