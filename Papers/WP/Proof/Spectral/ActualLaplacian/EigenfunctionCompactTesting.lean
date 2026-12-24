import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreGreen
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreDensity
import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness

/-! Compact testing against the original smooth square-integrable PDE sections. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory InnerProductSpace
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups _root_.Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator
open PartialSpectral
open WP.V5.Stage1.MarkedQuotientTransport
open WP.V5.Stage1.CriticalTrials
open WP.V5.Spectral.FunnelSmallSpectrumProof

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem zeroExtendedLift_mul (u v : ActualPDE.Surface Γ → ℂ) :
    ActualPDE.zeroExtendedLift Γ (u * v) =
      ActualPDE.zeroExtendedLift Γ u * ActualPDE.zeroExtendedLift Γ v := by
  funext z
  by_cases hz : 0 < z.im <;> simp [ActualPDE.zeroExtendedLift,hz]

/-- Compact testing for an arbitrary smooth square-integrable section and
its square-integrable actual Laplacian. -/
theorem compact_test_smooth_pair
    (u v : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hv : MemLp v 2 (ActualPDE.surfaceArea Γ))
    (hΔ : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = v (OrbitSurface.projection Γ z))
    (q : H Γ × H Γ) (hq : q ∈ compactCoreGraph Γ) :
    inner ℂ q.2 (hu.2.toLp u) = inner ℂ q.1 (hv.toLp v) := by
  obtain ⟨w,d,hw,hd,hwC,hD,hwq,hdq⟩ := (compactCoreGraph_mem_iff Γ q).mp hq
  let S := tsupport w
  let p := OrbitSurface.projection Γ UpperHalfPlane.I
  obtain ⟨R,hR⟩ := hwC.isBounded.subset_closedBall p
  obtain ⟨χ,hχ,hχContinuous,hχC,hχOne⟩ := exists_actual_compact_ball_cutoff Γ p (R+1)
  let u₀ := χ * u
  have huc : Continuous u := by
    apply (OrbitSurface.continuous_iff Γ u).mpr
    have he : u ∘ OrbitSurface.projection Γ =
        ActualPDE.zeroExtendedLift Γ u ∘ (fun z : ℍ => (z : ℂ)) := by
      funext z
      simp [ActualPDE.zeroExtendedLift,z.im_pos]
    rw [he]
    exact hu.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
      (fun z => z.im_pos)
  have hu₀C : HasCompactSupport u₀ := hχC.mono' (fun x hx =>
    subset_closure (fun he => hx (by simp [u₀,he])))
  have hu₀ : ActualPDE.IsSmoothSquareIntegrable Γ u₀ := by
    refine ⟨?_,(hχContinuous.mul huc).memLp_of_hasCompactSupport hu₀C⟩
    rw [zeroExtendedLift_mul]
    exact hχ.mul hu.1
  obtain ⟨v₀,_,_,hv₀,hD₀⟩ := exists_actual_compact_laplacian Γ u₀ hu₀.1 hu₀C
  have hdZero (x : ActualPDE.Surface Γ) (hx : x ∉ S) : d x = 0 := by
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ x
    rw [←hD z]
    exact positive_expression_off_support Γ w z hx
  have huSame (x : ActualPDE.Surface Γ) (hx : x ∈ S) : u₀ x = u x := by
    have h := hχOne (Metric.closedBall_subset_closedBall (by linarith) (hR hx))
    simp [u₀,h]
  have hvSame (x : ActualPDE.Surface Γ) (hx : x ∈ S) : v₀ x = v x := by
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ x
    have hz : OrbitSurface.projection Γ z ∈ Metric.ball p (R+1) :=
      Metric.closedBall_subset_ball (by linarith) (hR hx)
    have hLift : ActualPDE.zeroExtendedLift Γ u₀ =ᶠ[𝓝 (z:ℂ)]
        ActualPDE.zeroExtendedLift Γ u := by
      rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq]
      change ∀ᶠ y : ℍ in 𝓝 z,
        ActualPDE.zeroExtendedLift Γ u₀ (y:ℂ) = ActualPDE.zeroExtendedLift Γ u (y:ℂ)
      filter_upwards [(Metric.isOpen_ball.preimage (OrbitSurface.continuous_projection Γ)).mem_nhds hz]
        with y hy
      have h := hχOne (Metric.ball_subset_closedBall hy)
      simp [ActualPDE.zeroExtendedLift,y.im_pos,u₀,h]
    rw [←hD₀ z,←hΔ z]
    unfold ActualPDE.positiveHyperbolicExpression
    rw [(laplacian_congr_nhds hLift).eq_of_nhds]
  have hSym := compactCoreGraph_green_symmetry Γ q (hu₀.2.toLp u₀,hv₀.toLp v₀) hq
    (Submodule.subset_span ⟨u₀,v₀,hu₀,hv₀,hu₀C,hD₀,rfl,rfl⟩)
  have hA : inner ℂ q.2 (hu.2.toLp u) = inner ℂ q.2 (hu₀.2.toLp u₀) := by
    rw [←hdq,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hd.coeFn_toLp,hu.2.coeFn_toLp,hu₀.2.coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁,h₂,h₃]
    by_cases h : x ∈ S
    · rw [huSame x h]
    · rw [hdZero x h,inner_zero_left,inner_zero_left]
  have hB : inner ℂ q.1 (hv₀.toLp v₀) = inner ℂ q.1 (hv.toLp v) := by
    rw [←hwq,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw.2.coeFn_toLp,hv₀.coeFn_toLp,
      hv.coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁,h₂,h₃]
    by_cases h : x ∈ S
    · rw [hvSame x h]
    · rw [image_eq_zero_of_notMem_tsupport h,inner_zero_left,inner_zero_left]
  exact hA.trans (hSym.trans hB)


theorem compact_test_eigenSection_pair
    (lam : ℝ) (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsEigenSection Γ lam u)
    (q : H Γ × H Γ) (hq : q ∈ compactCoreGraph Γ) :
    inner ℂ q.2 (hu.1.2.toLp u) = inner ℂ q.1 ((lam : ℂ) • hu.1.2.toLp u) := by
  rw [← MemLp.toLp_const_smul]
  exact compact_test_smooth_pair Γ u ((lam : ℂ) • u) hu.1 (hu.1.2.const_smul _) hu.2 q hq

end WP.V5.Task2.CriticalMoving.ActualOperator
