import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.MobiusLaplacian
import Papers.WP.Proof.Spectral.CriticalMatching.LocalTrialTransport.LiftTransport
import Papers.WP.Proof.Spectral.CriticalMatching.LocalTrialTransport.PartialLaplacian
import Papers.WP.Proof.Spectral.V5ActualLaplacian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.MarkedQuotientTransport
open Set Filter MeasureTheory
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.LocalTrialTransport
open scoped UpperHalfPlane MatrixGroups Topology

theorem lift_eventually_zero (Γ : Subgroup SL(2,ℝ))
    (u : ActualPDE.Surface Γ → ℂ) (z : ℍ)
    (hz : OrbitSurface.projection Γ z ∉ tsupport u) :
    ActualPDE.zeroExtendedLift Γ u =ᶠ[𝓝 (z:ℂ)] 0 := by
  have he := (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto
    (OrbitSurface.continuous_projection Γ).continuousAt
  rw [←UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq]
  change (fun w : ℍ => ActualPDE.zeroExtendedLift Γ u (w:ℂ)) =ᶠ[𝓝 z] 0
  exact he.mono fun w hw => by
    delta ActualPDE.zeroExtendedLift
    dsimp only
    rw [dite_eq_left (show 0 < (w:ℂ).im from w.im_pos)]
    exact hw

theorem positive_expression_off_support (Γ : Subgroup SL(2,ℝ))
    (u : ActualPDE.Surface Γ → ℂ) (z : ℍ)
    (hz : OrbitSurface.projection Γ z ∉ tsupport u) :
    ActualPDE.positiveHyperbolicExpression Γ u z=0 := by
  have he := (InnerProductSpace.laplacian_congr_nhds (lift_eventually_zero Γ u z hz)).eq_of_nhds
  delta ActualPDE.positiveHyperbolicExpression
  have hzero : Laplacian.laplacian (0 : ℂ → ℂ)=0 :=
    InnerProductSpace.laplacian_const (E := ℂ) (c := (0:ℂ))
  rw [he,hzero]
  simp

/-- Coordinate invariance for the same actual deck group; no equivariance
of an unknown operator is assumed. -/
theorem actual_positive_expression_invariant (Γ : Subgroup SL(2,ℝ))
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) ActualPDE.upperHalfPlaneSet)
    (a : Γ) (z : ℍ) :
    ActualPDE.positiveHyperbolicExpression Γ u (a • z)=
      ActualPDE.positiveHyperbolicExpression Γ u z := by
  let F := ActualPDE.zeroExtendedLift Γ u
  have hopen : IsOpen ActualPDE.upperHalfPlaneSet := isOpen_lt continuous_const Complex.continuous_im
  have hf : ContDiffAt ℝ 2 F (a • z:ℍ) :=
    (hu.contDiffAt (hopen.mem_nhds (a • z).im_pos)).of_le (by simp)
  have he : F ∘ mobiusExpression (a:SL(2,ℝ)) =ᶠ[𝓝 (z:ℂ)] F := by
    filter_upwards [hopen.mem_nhds z.im_pos] with w hw
    let y : ℍ := ⟨w,hw⟩
    change F (mobiusExpression (a:SL(2,ℝ)) (y:ℂ))=F (y:ℂ)
    rw [mobiusExpression_coe]
    dsimp only [F]
    delta ActualPDE.zeroExtendedLift
    rw [dite_eq_left (show 0 < (((a:SL(2,ℝ)) • y:ℍ):ℂ).im from ((a:SL(2,ℝ)) • y:ℍ).im_pos),
      dite_eq_left (show 0 < (y:ℂ).im from y.im_pos)]
    exact congrArg u (OrbitSurface.projection_smul Γ a y)
  have hp := positive_hyperbolic_pullback F (a:SL(2,ℝ)) z hf
  rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds] at hp
  exact hp.symm

theorem actual_positive_expression_continuous (Γ : Subgroup SL(2,ℝ))
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) ActualPDE.upperHalfPlaneSet) :
    Continuous (ActualPDE.positiveHyperbolicExpression Γ u) := by
  have hopen : IsOpen ActualPDE.upperHalfPlaneSet := isOpen_lt continuous_const Complex.continuous_im
  have hj : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℂ => ActualPDE.zeroExtendedLift Γ u p.2)
      (univ ×ˢ ActualPDE.upperHalfPlaneSet) :=
    hu.comp contDiff_snd.contDiffOn (fun p hp => hp.2)
  exact (hyperbolic_expression_continuous (isOpen_univ.prod hopen) hj).comp_continuous
    (show Continuous (fun z : ℍ => ((0:ℝ),(z:ℂ))) by fun_prop)
    (fun z => ⟨mem_univ _,z.im_pos⟩)

/-- Every genuine compact C∞ raw function has an actual descended compact
continuous L² Laplacian on the same quotient and same area. The companion is
constructed, not added as a domain or residual field. -/
theorem exists_actual_compact_laplacian (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) ActualPDE.upperHalfPlaneSet)
    (hc : HasCompactSupport u) :
    ∃ v : ActualPDE.Surface Γ → ℂ, Continuous v ∧ HasCompactSupport v ∧
      MemLp v 2 (ActualPDE.surfaceArea Γ) ∧
      ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z=
        v (OrbitSurface.projection Γ z) := by
  let v : ActualPDE.Surface Γ → ℂ := Quotient.lift
    (ActualPDE.positiveHyperbolicExpression Γ u) (by
      intro z w hz
      have he : OrbitSurface.projection Γ z=OrbitSurface.projection Γ w := Quotient.sound hz
      obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp he
      exact (ha ▸ actual_positive_expression_invariant Γ u hu a z).symm)
  have hd : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z=
      v (OrbitSurface.projection Γ z) := fun z => rfl
  have hv : Continuous v := by
    apply (OrbitSurface.continuous_iff Γ v).mpr
    convert actual_positive_expression_continuous Γ u hu using 1
    funext z
    exact (hd z).symm
  have hvc : HasCompactSupport v := by
    apply hc.mono'
    intro x hx
    by_contra hn
    obtain ⟨z,rfl⟩ := (OrbitSurface.isOpenQuotientMap_projection Γ).surjective x
    exact hx ((hd z).symm.trans (positive_expression_off_support Γ u z hn))
  exact ⟨v,hv,hvc,hv.memLp_of_hasCompactSupport hvc,hd⟩

/-- The genuine companion just constructed enters the ORIGINAL compact core
and hence the ORIGINAL closed differential graph. -/
theorem compact_smooth_in_actual_closed_graph (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hc : HasCompactSupport u) :
    ∃ (v : ActualPDE.Surface Γ → ℂ) (hv : MemLp v 2 (ActualPDE.surfaceArea Γ)),
      (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z=
        v (OrbitSurface.projection Γ z)) ∧
      (hu.2.toLp u,hv.toLp v) ∈ ActualOperator.closedDifferentialGraph Γ := by
  obtain ⟨v,_,_,hv,hd⟩ := exists_actual_compact_laplacian Γ u hu.1 hc
  refine ⟨v,hv,hd,?_⟩
  change (hu.2.toLp u,hv.toLp v) ∈ closure (ActualOperator.compactCoreGraph Γ : Set _)
  apply subset_closure
  apply Submodule.subset_span
  exact ⟨u,v,hu,hv,hc,hd,rfl,rfl⟩

end WP.V5.Stage1.MarkedQuotientTransport
