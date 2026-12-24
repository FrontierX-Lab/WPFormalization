import Papers.WP.Proof.Spectral.Classical.ActualNodalFormApproximation
import Papers.WP.Proof.Spectral.Classical.ActualAnnularDirichletQuarter
import Papers.WP.Proof.Spectral.Classical.ActualQuarterSpectrumLowerBound
import Papers.WP.Proof.Spectral.Classical.ActualEigenvectorOpenZero
import Papers.WP.Proof.Spectral.OperatorFormCore.BottomEigenvalue

/-! The exact quarter endpoint exclusion for a cyclic ambient nodal component. -/

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped UpperHalfPlane MatrixGroups ContDiff

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Stage1.CyclicMetric
open WP.V5.Spectral.PositiveGround WP.V5.Spectral.OperatorFormCore

attribute [local instance] Classical.propDecidable

private theorem l2_limit_of_pointwise_eventually_eq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : ℕ → X → ℂ) (v : X → ℂ)
    (hf : ∀ n, MemLp (f n) 2 μ) (hv : MemLp v 2 μ)
    (hBound : ∀ n p, ‖f n p‖ ≤ ‖v p‖)
    (hPoint : ∀ p, ∀ᶠ n in atTop, f n p = v p) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hv.toLp v)) := by
  let d (p : X) : ℝ := 4 * ‖v p‖ ^ 2
  have hd : Integrable d μ :=
    ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).const_mul 4
  have hZero : (∫ _ : X, (0 : ℝ) ∂μ) = 0 := integral_zero _ _
  have hE : Tendsto (fun n => ∫ p, ‖(f n - v) p‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    rw [← hZero]
    apply tendsto_integral_of_dominated_convergence d
      (fun n => ((hf n).aestronglyMeasurable.sub hv.aestronglyMeasurable).norm.pow 2) hd
    · intro n
      apply ae_of_all
      intro p
      change ‖‖f n p - v p‖ ^ 2‖ ≤ d p
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hTri := (norm_sub_le (f n p) (v p)).trans (add_le_add (hBound n p) le_rfl)
      calc
        ‖f n p - v p‖ ^ 2 ≤ (‖v p‖ + ‖v p‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hTri 2
        _ = d p := by unfold d; ring
    · exact ae_of_all _ fun p => tendsto_const_nhds.congr'
        ((hPoint p).mono fun n hn => by simp [hn])
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hNorm (n : ℕ) : ‖(hf n).toLp (f n) - hv.toLp v‖ =
      Real.sqrt (∫ p, ‖(f n - v) p‖ ^ 2 ∂μ) := by
    rw [← MemLp.toLp_sub (hf n) hv,
      ← ActualOperator.complexLp_norm_sq_eq_integral ((hf n).sub hv)]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  have hC : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto
  have h := hC.comp hE
  change Tendsto (fun n => Real.sqrt (∫ p, ‖(f n - v) p‖ ^ 2 ∂μ)) atTop
    (𝓝 (Real.sqrt 0)) at h
  simpa only [hNorm, Real.sqrt_zero] using h

private theorem actual_quotient_compact_test_graph_energy
    (H : Subgroup SL(2, ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph H))
    (f : ActualPDE.Surface H → ℂ) (hf : ActualPDE.IsSmoothSquareIntegrable H f)
    (hfK : HasCompactSupport f) :
    let A := ActualOperator.laplacian H hG
    ∃ z : A.domain, (z : ActualOperator.H H) = hf.2.toLp f ∧
      (inner ℂ (z : ActualOperator.H H) (A z)).re =
        ∫ p, complexSurfaceGradientDensity H f (hf.1.of_le (by simp)) p ∂ActualPDE.surfaceArea H := by
  intro A
  obtain ⟨r, _, _, hr, hEq⟩ := WP.V5.Stage1.MarkedQuotientTransport.exists_actual_compact_laplacian
    H f hf.1 hfK
  let p : ActualOperator.H H × ActualOperator.H H := (hf.2.toLp f,hr.toLp r)
  have hCore : p ∈ ActualOperator.compactCoreGraph H :=
    (WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff H p).mpr ⟨f,r,hf,hr,hfK,hEq,rfl,rfl⟩
  have hp : p ∈ A.graph := ActualOperator.compactGraph_le_laplacian_graph H hG hCore
  obtain ⟨z,hz₁,hz₂⟩ := A.mem_graph_iff.mp hp
  obtain ⟨e,_,_,_,he,hInner⟩ :=
    ActualOperator.exists_compactCore_energy_density_eq_inner H p hf hr hfK hEq rfl rfl
  let hf₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift H f) UpperHalfPlane.upperHalfPlaneSet :=
    hf.1.of_le (by simp)
  have hE : complexSurfaceGradientDensity H f hf₁ = e := by
    funext q
    obtain ⟨y,rfl⟩ := OrbitSurface.projection_surjective H q
    rw [he y,complexSurfaceGradientDensity_projection]
  refine ⟨z,hz₁,?_⟩
  change (inner ℂ (z : ActualOperator.H H) (A z)).re =
    ∫ q, complexSurfaceGradientDensity H f hf₁ q ∂ActualPDE.surfaceArea H
  rw [hz₁,hz₂,hE,hInner]

private theorem actual_cyclic_spectrum_quarter
    (H : Subgroup SL(2, ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph H)) (g : SL(2, ℝ))
    (hH : H = Subgroup.zpowers g) :
    realSpectrum (ActualOperator.laplacian H hG) ⊆ Ici (1 / 4) := by
  subst H
  exact actual_laplacian_realSpectrum_subset_quarter_of_compact (Subgroup.zpowers g) hG
    (actual_cyclic_compact_rayleigh_quarter g)

/-- A real actual eigenfunction at or below the quarter cannot change sign
if one positive component has a cyclic ambient deck-group image. -/
theorem actual_low_eigensection_no_sign_change_of_cyclic_positive_component
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (lam : ℝ) (hLam : lam ≤ 1 / 4)
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ lam u)
    (huReal : ∀ p, (u p).im = 0)
    (x : ℍ) (hx : 0 < (u (OrbitSurface.projection Γ x)).re)
    (g : SL(2, ℝ))
    (hg : componentGroup Γ
      (connectedComponentIn {p : ActualPDE.Surface Γ | 0 < (u p).re}
        (OrbitSurface.projection Γ x)) x = Subgroup.zpowers g) :
    ∀ p, 0 ≤ (u p).re := by
  intro p
  by_contra! hp
  let x₀ := OrbitSurface.projection Γ x
  let U : Set (ActualPDE.Surface Γ) := {p | 0 < (u p).re}
  let D := connectedComponentIn U x₀
  have hDU : D ⊆ U := connectedComponentIn_subset U x₀
  have hxD : x₀ ∈ D := mem_connectedComponentIn hx
  have huCont := actual_complex_surface_continuous Γ u (hu.1.1.of_le (by simp))
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp huCont)
  have hD : IsOpen D := hU.connectedComponentIn
  let : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  let : ConnectedSpace D := isConnected_iff_connectedSpace.mp (isConnected_connectedComponentIn_iff.mpr hx)
  let : PathConnectedSpace D := PathConnectedSpace.of_locallyPathConnectedSpace
  let H := componentGroup Γ D x
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ (componentGroup_le Γ D x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ (componentGroup_le Γ D x)
  let A := OrbitSurface.projection H '' connectedComponentIn (OrbitSurface.projection Γ ⁻¹' D) x
  let f := SubgroupLoops.inclusion H Γ (componentGroup_le Γ D x)
  obtain ⟨hA,⟨homeo,hHomeo⟩,hMP⟩ := actual_pathConnected_component_openHomeomorph_area Γ D hD x hxD
  have hPreserving : MeasurePreserving f ((ActualPDE.surfaceArea H).restrict A)
      ((ActualPDE.surfaceArea Γ).restrict D) := hMP
  let v := D.indicator u
  let m := ∫ q, ‖v q‖ ^ 2 ∂ActualPDE.surfaceArea Γ
  obtain ⟨hm,w,hw,hwK,hwB,hwPoint,hwMass,hwEnergy⟩ :=
    actual_positive_eigencomponent_form_approximation Γ lam u hu huReal x₀ hx
  have hTrans (n : ℕ) := actual_pathConnected_region_compact_smooth_transplant Γ D hD x hxD
    (w n) (hw n) (hwK n).1 (hwK n).2
  choose wH hwH hwHK hwHEq hwHMass hwHEnergy using hTrans
  have hwFormula (n : ℕ) (q : ActualPDE.Surface H) :
      wH n q = if q ∈ A then w n (f q) else 0 := hwHEq n q
  let vH : ActualPDE.Surface H → ℂ := A.indicator (u ∘ f)
  have hvH : MemLp vH 2 (ActualPDE.surfaceArea H) :=
    (memLp_indicator_iff_restrict hA.measurableSet).mpr ((hu.1.2.restrict D).comp_measurePreserving hMP)
  let L := hvH.toLp vH
  have hF (q : A) : f q.val ∈ D := (hHomeo q) ▸ (homeo q).property
  have hvHLq (q : ActualPDE.Surface H) : ‖vH q‖ ^ 2 =
      A.indicator (fun a => ‖u (f a)‖ ^ 2) q := by
    by_cases hq : q ∈ A <;> simp [vH,hq]
  have hvLq (q : ActualPDE.Surface Γ) : ‖v q‖ ^ 2 =
      D.indicator (fun a => ‖u a‖ ^ 2) q := by
    by_cases hq : q ∈ D <;> simp [v,hq]
  have hLnorm : ‖L‖ ^ 2 = m := by
    change ‖hvH.toLp vH‖ ^ 2 = ∫ q, ‖v q‖ ^ 2 ∂ActualPDE.surfaceArea Γ
    rw [ActualOperator.complexLp_norm_sq_eq_integral hvH]
    simp_rw [hvHLq,hvLq]
    rw [integral_indicator hA.measurableSet,integral_indicator hD.measurableSet]
    change (∫ q in A, ‖u (f q)‖ ^ 2 ∂ActualPDE.surfaceArea H) =
      ∫ q in D, ‖u q‖ ^ 2 ∂ActualPDE.surfaceArea Γ
    rw [← hPreserving.map_eq]
    have hMeas : AEStronglyMeasurable (fun q : ActualPDE.Surface Γ => ‖u q‖ ^ 2)
        (Measure.map f ((ActualPDE.surfaceArea H).restrict A)) :=
      (huCont.norm.pow 2).aestronglyMeasurable
    exact (integral_map hPreserving.measurable.aemeasurable hMeas).symm
  have hLNe : L ≠ 0 := by
    intro hz
    rw [hz,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hLnorm
    exact hm.ne' hLnorm.symm
  let : Nontrivial (ActualOperator.H H) := nontrivial_of_ne L 0 hLNe
  have hLimit : Tendsto (fun n => (hwH n).2.toLp (wH n)) atTop (𝓝 L) := by
    apply l2_limit_of_pointwise_eventually_eq wH vH (fun n => (hwH n).2) hvH
    · intro n q
      rw [hwFormula n q]
      by_cases hq : q ∈ A
      · have hDq := hF ⟨q,hq⟩
        rw [ite_eq_left hq, show vH q = u (f q) from Set.indicator_of_mem hq _]
        have hb : ‖w n (f q)‖ ≤ ‖v (f q)‖ := (hwB n (f q)).2.2
        rwa [show v (f q) = u (f q) from Set.indicator_of_mem hDq _] at hb
      · rw [ite_eq_right hq, show vH q = 0 from Set.indicator_of_notMem hq _]
    · intro q
      by_cases hq : q ∈ A
      · have hDq := hF ⟨q,hq⟩
        exact (hwPoint (f q)).mono fun n hn => by
          change w n (f q) = v (f q) at hn
          rwa [hwFormula n q, ite_eq_left hq,
            show vH q = u (f q) from Set.indicator_of_mem hq _,
            ← show v (f q) = u (f q) from Set.indicator_of_mem hDq _]
      · exact Eventually.of_forall fun n => by
          rw [hwFormula n q, ite_eq_right hq, show vH q = 0 from Set.indicator_of_notMem hq _]
  let hG := ActualOperator.closedDifferentialGraph_singleValued H
  let Δ := ActualOperator.laplacian H hG
  let β := sInf (realSpectrum Δ)
  have hΔ := ActualOperator.laplacian_selfAdjoint H hG
  have hClosed := ActualOperator.actual_laplacian_closed H hG
  have hNonneg := ActualOperator.laplacian_nonnegative H hG
  have hLeast : IsLeast (realSpectrum Δ) β := nonnegative_realSpectrum_isLeast Δ hΔ hClosed hNonneg
  have hBeta : (1 / 4 : ℝ) ≤ β := actual_cyclic_spectrum_quarter H hG g hg hLeast.1
  have hGraph (n : ℕ) := actual_quotient_compact_test_graph_energy H hG
    (wH n) (hwH n) (hwHK n)
  choose y hyMass hyEnergy using hGraph
  have hYL : Tendsto (fun n => (y n : ActualOperator.H H)) atTop (𝓝 L) := by
    simpa only [hyMass] using hLimit
  have hYEnergy : Tendsto (fun n => (inner ℂ (y n : ActualOperator.H H) (Δ (y n))).re)
      atTop (𝓝 (lam * m)) := by
    have hEq (n : ℕ) : (inner ℂ (y n : ActualOperator.H H) (Δ (y n))).re =
        ∫ q, complexSurfaceGradientDensity Γ (w n) ((hw n).1.of_le (by simp)) q
          ∂ActualPDE.surfaceArea Γ := (hyEnergy n).trans (hwHEnergy n)
    exact hwEnergy.congr' (Eventually.of_forall fun n => (hEq n).symm)
  have hEBeta : Tendsto (fun n => β * ‖(y n : ActualOperator.H H)‖ ^ 2) atTop (𝓝 (β * m)) := by
    simpa only [hLnorm] using (hYL.norm.pow 2).const_mul β
  have hLe := le_of_tendsto_of_tendsto hEBeta hYEnergy (Eventually.of_forall
    fun n => actual_spectralBottom_mul_norm_sq_le Δ hΔ hClosed hNonneg (y n))
  have hEq : β = lam := le_antisymm (le_of_mul_le_mul_right hLe hm) (hLam.trans hBeta)
  have hEY : Tendsto (fun n => (inner ℂ (y n : ActualOperator.H H) (Δ (y n))).re)
      atTop (𝓝 (β * ‖L‖ ^ 2)) := by simpa only [hEq,hLnorm] using hYEnergy
  have hEigen : L ∈ eigenspace Δ β :=
    mem_eigenspace_of_bottom_form_limit Δ hΔ hClosed hNonneg y L hYL hEY
  let W : Set (ActualPDE.Surface H) := f ⁻¹' {q | (u q).re < 0}
  have hW : IsOpen W := (isOpen_lt (Complex.continuous_re.comp huCont) continuous_const).preimage f.continuous
  have hWNe : W.Nonempty := by
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
    refine ⟨OrbitSurface.projection H z,?_⟩
    change (u (f (OrbitSurface.projection H z))).re < 0
    rw [show f (OrbitSurface.projection H z) = OrbitSurface.projection Γ z from
      SubgroupLoops.inclusion_projection H Γ (componentGroup_le Γ D x) z]
    exact hp
  have hVPos (q : ActualPDE.Surface H) : (vH q).im = 0 ∧ 0 ≤ (vH q).re := by
    by_cases hq : q ∈ A
    · rw [show vH q = u (f q) from Set.indicator_of_mem hq _]
      exact ⟨huReal _, (hDU (hF ⟨q,hq⟩)).le⟩
    · simp [vH,hq]
  have hVZero (q : ActualPDE.Surface H) (hq : q ∈ W) : vH q = 0 := by
    have hqA : q ∉ A := by
      intro hAq
      have hPos : 0 < (u (f q)).re := hDU (hF ⟨q,hAq⟩)
      have hNeg : (u (f q)).re < 0 := hq
      exact lt_asymm hPos hNeg
    exact Set.indicator_of_notMem hqA _
  have hAEL : L =ᵐ[ActualPDE.surfaceArea H] vH := hvH.coeFn_toLp
  have hLpPos : ∀ᵐ q ∂ActualPDE.surfaceArea H, (L q).im = 0 ∧ 0 ≤ (L q).re :=
    hAEL.mono fun q hq => hq ▸ hVPos q
  have hLpZero : ∀ᵐ q ∂ActualPDE.surfaceArea H, q ∈ W → L q = 0 :=
    hAEL.mono fun q hq hWq => hq.trans (hVZero q hWq)
  exact actual_nonnegative_eigenvector_no_open_zero H hG
    ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans hBeta) L hEigen hLNe hLpPos W hW hWNe hLpZero

end WP.V5.Spectral.Classical
