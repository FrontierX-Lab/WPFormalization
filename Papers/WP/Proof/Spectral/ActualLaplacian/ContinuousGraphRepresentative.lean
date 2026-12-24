import Papers.WP.Proof.Spectral.ActualLaplacian.ActualAdjointWeakEquation
import Papers.WP.Proof.Spectral.ActualLaplacian.ActualChartLocalL2
import Math.Analysis.WeakElliptic.WeakLocallyL2Regularity

/-! The original Hilbert graph of the actual Laplacian has unique continuous
representatives locally, even when its Laplacian is only square-integrable. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Filter MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups ContDiff ComplexConjugate ENNReal Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel WP.V5.Spectral.FilledWeightCocycle

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem chart_laplacian_source_locallyL2 (d : H Γ) (p : ActualPDE.Surface Γ)
    {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ (chartAt ℂ p).target) :
    MemLp (fun w => -conj (d ((chartAt ℂ p).symm w)) / (w.im : ℂ)^2) 2 (volume.restrict K) := by
  let e := chartAt ℂ p
  let a (w : ℂ) := -((w.im : ℂ)^2)⁻¹
  have hc : ContinuousOn a K := by
    have hb : ContinuousOn (fun w : ℂ => (w.im : ℂ)^2) K :=
      ((Complex.continuous_ofReal.comp Complex.continuous_im).pow 2).continuousOn
    exact (hb.inv₀ (fun w hw => pow_ne_zero _
      (Complex.ofReal_ne_zero.mpr (oldChart_target_im Γ p w (hsub hw)).ne'))).neg
  obtain ⟨B,hB⟩ := (hK.image_of_continuousOn hc.norm).bddAbove
  have ha : MemLp a ∞ (volume.restrict K) := memLp_top_of_bound
    (hc.aestronglyMeasurable_of_isCompact hK hK.isClosed.measurableSet) B
    ((ae_restrict_mem hK.isClosed.measurableSet).mono fun w hw =>
      hB (mem_image_of_mem (fun z => ‖a z‖) hw))
  have hd := chart_compact_pullback_memLp Γ p d hK hsub
  have h : MemLp (a * (fun w => conj (d (e.symm w)))) 2 (volume.restrict K) := ha.mul hd
  apply (memLp_congr_ae (ae_of_all _ fun w => ?_)).mp h
  change -((w.im : ℂ)^2)⁻¹*conj (d (e.symm w)) = -conj (d (e.symm w))/(w.im : ℂ)^2
  rw [div_eq_mul_inv]
  ring

/-- The weak graph pair gives a continuous representative in a neighborhood
of each point of the actual Euclidean quotient chart. -/
theorem actual_adjoint_pair_chart_continuous (f d : H Γ)
    (hPair : (f,d) ∈ (compactCoreGraph Γ).adjoint) (p : ActualPDE.Surface Γ)
    (z : ℂ) (hz : z ∈ (chartAt ℂ p).target) :
    ∃ r>0, ball z r ⊆ (chartAt ℂ p).target ∧ ∃ g : ℂ → ℂ, Continuous g ∧
      g =ᵐ[volume.restrict (ball z r)] (fun w => conj (f ((chartAt ℂ p).symm w))) := by
  have hD : MemLp (d : ActualPDE.Surface Γ → ℂ) 2 (ActualPDE.surfaceArea Γ) := Lp.memLp d
  have h0 : (f,(0:ℂ) • f + hD.toLp d) ∈ (compactCoreGraph Γ).adjoint := by
    simpa only [zero_smul,zero_add,Lp.toLp_coeFn] using hPair
  apply WP.Analysis.WeakElliptic.local_continuous_representative_of_locallyL2_weak_tests
    (chartAt ℂ p).open_target
    (fun K hK hsub => chart_compact_pullback_memLp Γ p f hK hsub)
    (fun K hK hsub => chart_laplacian_source_locallyL2 Γ d p hK hsub) _ z hz
  intro φ hφ hφc hφS
  have hw := actual_adjoint_weak_forced_equation_complex Γ f 0 (d : ActualPDE.Surface Γ → ℂ)
    (Lp.stronglyMeasurable d).measurable hD h0 p φ hφ hφc hφS
  simpa only [map_zero,neg_zero,zero_div,mul_zero,zero_mul,integral_zero,zero_add] using hw

/-- A continuously represented patch of the true quotient L² vector. -/
theorem actual_adjoint_pair_local_continuous_representative (f d : H Γ)
    (hPair : (f,d) ∈ (compactCoreGraph Γ).adjoint) (p : ActualPDE.Surface Γ) :
    ∃ U : Set (ActualPDE.Surface Γ), IsOpen U ∧ p ∈ U ∧
      ∃ u : ActualPDE.Surface Γ → ℂ, ContinuousOn u U ∧
        u =ᵐ[(ActualPDE.surfaceArea Γ).restrict U] (f : ActualPDE.Surface Γ → ℂ) := by
  classical
  let e := chartAt ℂ p
  let z := e p
  have hz : z ∈ e.target := mem_chart_target ℂ p
  obtain ⟨r,hr,hrsub,a,ha,haAe⟩ := actual_adjoint_pair_chart_continuous Γ f d hPair p z hz
  let B := ball z r
  let U := e.symm '' B
  have hU : IsOpen U := e.isOpen_image_symm_of_subset_target isOpen_ball hrsub
  have hp : p ∈ U := ⟨z,mem_ball_self hr,e.left_inv (mem_chart_source ℂ p)⟩
  have hUs : U ⊆ e.source := fun _ ⟨w,hw,hx⟩ => hx ▸ e.map_target (hrsub hw)
  let v (w : ℂ) := conj (a w)
  let u := e.source.piecewise (v ∘ e) (fun _ => (0 : ℂ))
  have hv : Continuous v := Complex.continuous_conj.comp ha
  have hUeq {x : ActualPDE.Surface Γ} (hx : x ∈ e.source) : u x = v (e x) :=
    piecewise_eq_of_mem _ _ _ hx
  have hMeas : Measurable u :=
    (hv.comp_continuousOn e.continuousOn).measurable_piecewise
      continuous_const.continuousOn e.open_source.measurableSet
  have hCont : ContinuousOn u U :=
    ((hv.comp_continuousOn e.continuousOn).mono hUs).congr fun x hx => hUeq (hUs hx)
  let ρ (w : ℂ) := ENNReal.ofReal (1/w.im^2)
  let ν := (volume.restrict B).withDensity ρ
  have hMap : MeasurePreserving e.symm ν ((ActualPDE.surfaceArea Γ).restrict U) :=
    old_chart_inverse_measurePreserving Γ p isOpen_ball.measurableSet hrsub
  have hBa : ∀ᵐ w ∂ν, w ∈ B :=
    (withDensity_absolutelyContinuous (volume.restrict B) ρ).ae_le (ae_restrict_mem isOpen_ball.measurableSet)
  have hAv : ∀ᵐ w ∂ν, a w = conj (f (e.symm w)) :=
    (withDensity_absolutelyContinuous (volume.restrict B) ρ).ae_le haAe
  refine ⟨U,hU,hp,u,hCont,?_⟩
  rw [←hMap.map_eq]
  apply (ae_map_iff hMap.measurable.aemeasurable (measurableSet_eq_fun hMeas
    (Lp.stronglyMeasurable f).measurable)).mpr
  filter_upwards [hBa,hAv] with w hw he
  have hwt := hrsub hw
  rw [hUeq (e.map_target hwt),e.right_inv hwt]
  simp only [v,he,Complex.conj_conj]

/-- Local graph representatives agree on overlaps, giving a unique
continuous representative of the original graph's first coordinate. -/
theorem actual_adjoint_pair_has_continuous_representative (f d : H Γ)
    (hPair : (f,d) ∈ (compactCoreGraph Γ).adjoint) :
    ∃ u : ActualPDE.Surface Γ → ℂ, Continuous u ∧ u =ᵐ[ActualPDE.surfaceArea Γ] (f : ActualPDE.Surface Γ → ℂ) := by
  classical
  choose U hOpen hMem g hC hAe using fun p : ActualPDE.Surface Γ =>
    actual_adjoint_pair_local_continuous_representative Γ f d hPair p
  let u (x : ActualPDE.Surface Γ) := g x x
  have hAgree (p : ActualPDE.Surface Γ) : EqOn u (g p) (U p) := by
    intro x hx
    have hOpp : IsOpen (U x ∩ U p) := (hOpen x).inter (hOpen p)
    have hAE : g x =ᵐ[(ActualPDE.surfaceArea Γ).restrict (U x ∩ U p)] g p := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (inter_subset_left : U x ∩ U p ⊆ U x) (hAe x),
        ae_restrict_of_ae_restrict_of_subset (inter_subset_right : U x ∩ U p ⊆ U p) (hAe p)] with _ hx' hp'
      exact hx'.trans hp'.symm
    exact Measure.eqOn_open_of_ae_eq hAE hOpp ((hC x).mono inter_subset_left)
      ((hC p).mono inter_subset_right) ⟨hMem x,hx⟩
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun p =>
    ((hC p p (hMem p)).continuousAt ((hOpen p).mem_nhds (hMem p))).congr
      (show g p =ᶠ[𝓝 p] u from Filter.Eventually.mono ((hOpen p).mem_nhds (hMem p)) fun _ hx => (hAgree p hx).symm)
  have hCover : univ ⊆ ⋃ p,U p := fun p _ => mem_iUnion.mpr ⟨p,hMem p⟩
  obtain ⟨S,hCount,hS⟩ := isLindelof_univ.elim_countable_subcover U hOpen hCover
  have hAll (p : ActualPDE.Surface Γ) : ∀ᵐ x ∂ActualPDE.surfaceArea Γ, x ∈ U p → u x = f x := by
    apply (ae_restrict_iff' (hOpen p).measurableSet).mp
    filter_upwards [ae_restrict_mem (hOpen p).measurableSet,hAe p] with x hx he
    exact (hAgree p hx).trans he
  have hx : ∀ᵐ x ∂ActualPDE.surfaceArea Γ, ∀ p ∈ S, x ∈ U p → u x = f x :=
    (ae_ball_iff hCount).mpr fun p _ => hAll p
  refine ⟨u,hu,?_⟩
  filter_upwards [hx] with x hx
  obtain ⟨p,hp,hxU⟩ := mem_iUnion₂.mp (hS (mem_univ x))
  exact hx p hp hxU

#print axioms actual_adjoint_pair_has_continuous_representative

end WP.V5.Task2.CriticalMoving.ActualOperator
