import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualReferenceEndCutoff
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReferenceDefectTransitionSupport

/-! The actual reference defect on a compact original graph test has a
literal compact model representative, suitable for the real Green row. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ContDiff

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.MarkedQuotientTransport WP.V5.Stage1.CriticalTrials WP.V5.Stage1.FermiCollar

/-- The same reference defect used by the original nested resolvent acts
on compact graph tests as the original compact differential commutator. -/
theorem actual_reference_defect_compact_model_readout
    (H G : Subgroup SL(2, ℝ)) (hHG : H ≤ G)
    [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]
    (gG : GraphSingleValued (closedDifferentialGraph G))
    (gH : GraphSingleValued (closedDifferentialGraph H))
    (χ : ActualPDE.Surface H → ℂ)
    (hχ : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift H χ) ActualPDE.upperHalfPlaneSet)
    (K : Set (ActualPDE.Surface H)) (hχK : tsupport χ ⊆ K)
    (hK : Topology.IsClosedEmbedding (fun x : K => SubgroupLoops.inclusion H G hHG x.val))
    (T D : ActualPDE.L2Space G →L[ℂ] ActualPDE.L2Space H)
    (hRaw : ∀ (u : ActualPDE.Surface G → ℂ) (hu : MemLp u 2 (ActualPDE.surfaceArea G)),
      T (hu.toLp u) =ᵐ[ActualPDE.surfaceArea H]
        fun x => χ x * u (SubgroupLoops.inclusion H G hHG x))
    (hT : let A := laplacian G gG
      let B := laplacian H gH
      ∀ w : A.domain, ∃ h : T (w : ActualPDE.L2Space G) ∈ B.domain,
        B ⟨T (w : ActualPDE.L2Space G),h⟩ = T (A w) + D (A w - (-1 : ℂ) • (w : ActualPDE.L2Space G)))
    (p : ActualPDE.L2Space G × ActualPDE.L2Space G) (hp : p ∈ compactCoreGraph G) :
    let e := SubgroupLoops.inclusion H G hHG
    ∃ u v : ActualPDE.Surface G → ℂ, ∃ hu : ActualPDE.IsSmoothSquareIntegrable G u,
      HasCompactSupport u ∧ p.1 = hu.2.toLp u ∧
      (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression G u z = v (OrbitSurface.projection G z)) ∧
      ActualPDE.IsSmoothSquareIntegrable H (fun x => χ x * u (e x)) ∧
      ∃ d : ActualPDE.Surface H → ℂ, ∃ hd : MemLp d 2 (ActualPDE.surfaceArea H),
        Continuous d ∧ HasCompactSupport d ∧ D (p.2 - (-1 : ℂ) • p.1) = hd.toLp d ∧
        ∀ z : ℍ, d (OrbitSurface.projection H z) =
          ActualPDE.positiveHyperbolicExpression H (fun x => χ x * u (e x)) z -
          χ (OrbitSurface.projection H z) * v (OrbitSurface.projection G z) := by
  dsimp only
  let e := SubgroupLoops.inclusion H G hHG
  let A := laplacian G gG
  let B := laplacian H gH
  obtain ⟨u,v,hu,hv,hcu,hΔ,hU,hV⟩ := (compactCoreGraph_mem_iff G p).mp hp
  let f (x : ActualPDE.Surface H) := χ x * u (e x)
  let w (x : ActualPDE.Surface H) := χ x * v (e x)
  have hfK : HasCompactSupport f := hasCompactSupport_end_cutoff_pullback H G hHG u hcu χ K hχK hK
  have hfLift : ActualPDE.zeroExtendedLift H f =
      ActualPDE.zeroExtendedLift H χ * ActualPDE.zeroExtendedLift G u := by
    funext z
    by_cases hz : 0 < z.im
    · simp only [f,e,ActualPDE.zeroExtendedLift,dite_eq_left hz,Pi.mul_apply,
        SubgroupLoops.inclusion_projection]
    · simp only [ActualPDE.zeroExtendedLift,dite_eq_right hz,Pi.mul_apply,mul_zero]
  have hfS : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift H f) ActualPDE.upperHalfPlaneSet := by
    rw [hfLift]
    exact hχ.mul hu.1
  have hfC := actual_complex_surface_continuous H f (hfS.of_le (by simp))
  have hf : ActualPDE.IsSmoothSquareIntegrable H f := ⟨hfS,hfC.memLp_of_hasCompactSupport hfK⟩
  obtain ⟨g,hgC,hgc,hg,hΔg⟩ := exists_actual_compact_laplacian H f hfS hfK
  have hPair : (hf.2.toLp f,hg.toLp g) ∈ B.graph := by
    rw [laplacian_graph]
    exact subset_closure (Submodule.subset_span ⟨f,g,hf,hg,hfK,hΔg,rfl,rfl⟩)
  have hP : p ∈ A.graph := by rw [laplacian_graph]; exact subset_closure hp
  have hTf : hf.2.toLp f = T p.1 := by
    apply Lp.ext
    rw [← hU]
    exact hf.2.coeFn_toLp.trans (hRaw u hu.2).symm
  have hD := reference_defect_value_on_graph_pair A B (-1) T D hT p
    (hf.2.toLp f,hg.toLp g) hP hPair hTf
  have hvC : Continuous v := by
    apply (OrbitSurface.continuous_iff G v).mpr
    simpa only [Function.comp_def,← hΔ] using actual_positive_expression_continuous G u hu.1
  have hvK : HasCompactSupport v := by
    apply hcu.mono'
    intro x hx
    by_contra hx'
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective G x
    have h := positive_expression_off_support G u z hx'
    rw [hΔ] at h
    exact hx h
  have hwK : HasCompactSupport w := hasCompactSupport_end_cutoff_pullback H G hHG v hvK χ K hχK hK
  have hwC : Continuous w := (actual_complex_surface_continuous H χ (hχ.of_le (by simp))).mul
    (hvC.comp e.continuous)
  let d := g-w
  have hdC : Continuous d := hgC.sub hwC
  have hdK : HasCompactSupport d := hgc.sub hwK
  have hd : MemLp d 2 (ActualPDE.surfaceArea H) := hdC.memLp_of_hasCompactSupport hdK
  have hdEq : hg.toLp g - T p.2 = hd.toLp d := by
    apply Lp.ext
    rw [← hV]
    filter_upwards [hg.coeFn_toLp,hRaw v hv,hd.coeFn_toLp,Lp.coeFn_sub (hg.toLp g) (T (hv.toLp v))]
      with x h₁ h₂ h₃ h₄
    rw [h₄,Pi.sub_apply,h₁,h₂,h₃]
    rfl
  refine ⟨u,v,hu,hcu,hU.symm,hΔ,hf,d,hd,hdC,hdK,hD.trans hdEq,fun z => ?_⟩
  change g (OrbitSurface.projection H z) - χ (OrbitSurface.projection H z) *
    v (e (OrbitSurface.projection H z)) = _
  rw [← hΔg,SubgroupLoops.inclusion_projection]

end WP.V5.Spectral.SchulzeExact
