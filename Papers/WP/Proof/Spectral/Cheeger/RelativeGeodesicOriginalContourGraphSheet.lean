import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalLoopParameterLocality
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOldCurveLocalGraph
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalLogHeightChart

/-! The entire original embedded contour is one smooth graph on a sufficiently
small actual covering sheet, with the original loop parameter on that graph. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Filter Function Set Metric
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- A single actual sheet around an immersed original contour sees no
returning segment of that contour. Its literal graph follows the
original real parameter and has the given smooth horizontal inverse. -/
theorem original_periodic_contour_local_graph_sheet_in_coordinates
    (f : ClosedLoop (Space Γ C)) (hf : f.Simple)
    (coord : ℍ → ℂ) (hCoord : Injective coord) (hCoordContinuous : Continuous coord) (q : ℝ → ℍ) (hqc : Continuous q)
    (hq : ContDiff ℝ ∞ (fun s => coord (q s)))
    (hProject : ∀ s : unitInterval, OrbitSurface.projection Γ (q s.val) = (f.map s).val)
    (hPeriodic : Function.Periodic (OrbitSurface.projection Γ ∘ q) 1)
    (t : ℝ) (hRegular : deriv (fun s => coord (q s)) t ≠ 0)
    (O : Set (OrbitSurface Γ)) (hO : IsOpen O) (htO : OrbitSurface.projection Γ (q t) ∈ O) :
    ∃ (e : ℂ ≃L[ℝ] (ℝ × ℝ)) (g inv : ℝ → ℝ) (U : Set ℍ),
      let θ (s : ℝ) := (e (coord (q s))).1
      let v (s : ℝ) := (e (coord (q s))).2
      IsOpen U ∧ q t ∈ U ∧
      InjOn (OrbitSurface.projection Γ) U ∧
      OrbitSurface.projection Γ '' U ⊆ O ∧
      ContDiff ℝ ∞ g ∧
      ContinuousAt inv (θ t) ∧ inv (θ t) = t ∧
      (∀ᶠ s in 𝓝 t, v s = g (θ s)) ∧
      (∀ᶠ u in 𝓝 (θ t), θ (inv u) = u ∧ v (inv u) = g u) ∧
      ∀ z ∈ U, (OrbitSurface.projection Γ z ∈ Subtype.val '' f.trace ↔
        (e (coord z)).2 = g (e (coord z)).1) := by
  let π := OrbitSurface.projection Γ
  let p := π ∘ q
  let f₀ : ClosedLoop (OrbitSurface Γ) :=
    ⟨⟨Subtype.val ∘ f.map,continuous_subtype_val.comp f.map.continuous⟩,congrArg Subtype.val f.closed⟩
  have hf₀ : f₀.Simple := fun _ h₁ _ h₂ h =>
    hf h₁ h₂ (Subtype.ext h)
  have hfTrace : f₀.trace = Subtype.val '' f.trace := by
    change range ((Subtype.val : Space Γ C → OrbitSurface Γ) ∘ f.map) = Subtype.val '' range f.map
    exact range_comp _ _
  have hpc : Continuous p := (OrbitSurface.continuous_projection Γ).comp hqc
  obtain ⟨e,g,inv,hg,hInv,hInvT,hGraph,hRight⟩ := immersed_complex_curve_smooth_graph
    (fun s => coord (q s)) t (Eventually.of_forall fun s => hq.contDiffAt (x := s)) hRegular
  let θ (s : ℝ) := (e (coord (q s))).1
  let v (s : ℝ) := (e (coord (q s))).2
  obtain ⟨r,hr,hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ (q t)
  let B := ball (q t) r
  have hB : InjOn π B := by
    intro z hz w hw h
    exact congrArg Subtype.val (hIso.injective (a₁ := ⟨z,hz⟩) (a₂ := ⟨w,hw⟩) h)
  let hc : ∀ᶠ s in 𝓝 t, v s = g (θ s) ∧ q s ∈ B :=
    hGraph.and (hqc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr)))
  obtain ⟨V,hVsub,hV,hVt⟩ := _root_.mem_nhds_iff.mp hc
  obtain ⟨W,hW,hWt,hLocal⟩ := original_simple_loop_trace_from_local_parameters f₀ hf₀
    p hPeriodic hpc hProject t V hV hVt
  have hInvV : ∀ᶠ u in 𝓝 (θ t), inv u ∈ V := by
    have h := hInv (hV.mem_nhds (show inv (θ t) ∈ V from hInvT.symm ▸ hVt))
    exact h
  have hJ : ∀ᶠ u in 𝓝 (θ t), (θ (inv u) = u ∧ v (inv u) = g u) ∧ inv u ∈ V :=
    hRight.and hInvV
  obtain ⟨J,hJsub,hJo,hJt⟩ := _root_.mem_nhds_iff.mp hJ
  let E (z : ℍ) := (e (coord z)).1
  let U := (B ∩ π ⁻¹' (W ∩ O)) ∩ E ⁻¹' J
  have hU : IsOpen U := (isOpen_ball.inter ((hW.inter hO).preimage (OrbitSurface.continuous_projection Γ))).inter
    (hJo.preimage (continuous_fst.comp (e.continuous.comp hCoordContinuous)))
  have htU : q t ∈ U := ⟨⟨mem_ball_self hr,hWt,htO⟩,hJt⟩
  refine ⟨e,g,inv,U,hU,htU,hB.mono (inter_subset_left.trans inter_subset_left),
    ?_,hg,hInv,hInvT,hGraph,hRight,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact hz.1.2.2
  intro z hz
  change (π z ∈ Subtype.val '' f.trace ↔ _)
  rw [← hfTrace]
  constructor
  · intro h
    have hpz : π z ∈ p '' V ∩ W := hLocal ▸ ⟨h,hz.1.2.1⟩
    obtain ⟨s,hs,he⟩ := hpz.1
    have hGraphAt := hVsub hs
    have hEq : q s = z := hB hGraphAt.2 hz.1.1 he
    simpa only [θ,v,hEq] using hGraphAt.1
  · intro h
    obtain ⟨⟨hθ,hv⟩,hTime⟩ := hJsub hz.2
    have hEq : q (inv (E z)) = z := by
      apply hCoord
      apply e.injective
      exact Prod.ext hθ (hv.trans h.symm)
    have hpz : π z ∈ p '' V ∩ W := ⟨⟨inv (E z),hTime,congrArg π hEq⟩,hz.1.2.1⟩
    exact (hLocal.symm ▸ hpz : π z ∈ f₀.trace ∩ W).1

/-- The graph of the entire original contour in the actual log-height
coordinates, with the original parameter and its local inverse. -/
theorem original_periodic_contour_log_height_graph_sheet
    (f : ClosedLoop (Space Γ C)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun s => (q s : ℂ)))
    (hProject : ∀ s : unitInterval, OrbitSurface.projection Γ (q s.val) = (f.map s).val)
    (hPeriodic : Function.Periodic (OrbitSurface.projection Γ ∘ q) 1)
    (t : ℝ) (hRegular : deriv (fun s => (q s : ℂ)) t ≠ 0)
    (O : Set (OrbitSurface Γ)) (hO : IsOpen O) (htO : OrbitSurface.projection Γ (q t) ∈ O) :
    ∃ (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (g inv : ℝ → ℝ) (U : Set ℍ),
      let θ (s : ℝ) := (e (originalLogHeightChart (q s))).1
      let v (s : ℝ) := (e (originalLogHeightChart (q s))).2
      IsOpen U ∧ q t ∈ U ∧
      InjOn (OrbitSurface.projection Γ) U ∧
      OrbitSurface.projection Γ '' U ⊆ O ∧
      ContDiff ℝ ∞ g ∧
      ContinuousAt inv (θ t) ∧ inv (θ t) = t ∧
      (∀ᶠ s in 𝓝 t, v s = g (θ s)) ∧
      (∀ᶠ u in 𝓝 (θ t), θ (inv u) = u ∧ v (inv u) = g u) ∧
      ∀ z ∈ U, (OrbitSurface.projection Γ z ∈ Subtype.val '' f.trace ↔
        (e (originalLogHeightChart z)).2 = g (e (originalLogHeightChart z)).1) := by
  let χ := Complex.equivRealProdCLM.symm
  let c (z : ℍ) := χ (originalLogHeightChart z)
  have hC : Continuous c := χ.continuous.comp originalLogHeightChart.continuous
  have hI : Injective c := χ.injective.comp originalLogHeightChart.injective
  have hqc : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  have hqp := contDiff_originalLogHeightChart_comp q hq
  have hCS : ContDiff ℝ ∞ (fun s => c (q s)) := χ.contDiff.comp hqp
  have hR := original_log_height_derivative_ne_zero q hq t hRegular
  have hD : HasDerivAt (fun s => c (q s))
      (χ (deriv (fun s => originalLogHeightChart (q s)) t)) t :=
    χ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hqp.differentiable (by simp) t).hasDerivAt
  have hCR : deriv (fun s => c (q s)) t ≠ 0 := by
    rw [hD.deriv]
    intro h
    exact hR (χ.injective (h.trans (χ.map_zero.symm)))
  obtain ⟨e,g,inv,U,h⟩ := original_periodic_contour_local_graph_sheet_in_coordinates
    f hf c hI hC q hqc hCS hProject hPeriodic t hCR O hO htO
  exact ⟨χ.trans e,g,inv,U,h⟩

end WP.Spectral.RelativeGeodesic
