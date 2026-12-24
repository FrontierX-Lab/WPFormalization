import Papers.WP.Proof.Spectral.Joint.MeasurableCorePair
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreRepresentatives

/-! Every original test pair is captured by the periodization of a plane pair. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Metric Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ENNReal ContDiff

namespace WP.V5.Task2.CriticalMoving.Joint.TestPlane

open WP.Geometry.HyperbolicModel WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Stage1.CriticalTrials ActualOperator

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem exists_test (u : ActualPDE.Surface Γ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) (hs : HasCompactSupport u) :
    ∃ (N : ℕ) (p : Pair N), period Γ p.val.1 = u := by
  let o := UpperHalfPlane.I
  let π := OrbitSurface.projection Γ
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (π o)
  obtain ⟨χ, hχ, _, hS, _, hOne⟩ := exists_quotient_cutoff_partition Γ o R
  obtain ⟨N, hN⟩ := exists_nat_ge (R + 1)
  let f (w : ℂ) := (χ w : ℂ) * ActualPDE.zeroExtendedLift Γ u w
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    contDiff_cutoff_mul_upper hχ (hS.trans (by rintro _ ⟨z, _, rfl⟩; exact z.im_pos)) hu.1
  have hsf : tsupport f ⊆ tsupport χ := by
    apply closure_mono
    intro w hw
    exact fun h => hw (by simp [f, h])
  obtain ⟨p, hp⟩ := pair_of_plane (N := N) hf
    (hsf.trans (hS.trans (image_mono (closedBall_subset_closedBall hN))))
  refine ⟨N, p, ?_⟩
  funext q
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
  rw [period_projection, hp]
  have he (γ : Γ) :
      f ((γ • z : ℍ) : ℂ) = (χ (mobiusComplex (γ : SL(2, ℝ)) (z : ℂ)) : ℂ) * u (π z) := by
    unfold f
    rw [zeroExtendedLift_coe, OrbitSurface.projection_smul, mobiusComplex,
      UpperHalfPlane.ofComplex_apply]
    rfl
  simp_rw [he]
  rw [tsum_mul_right, ← Complex.ofReal_tsum]
  change (orbitPeriodized Γ χ (z : ℂ) : ℂ) * u (π z) = u (π z)
  by_cases hz : u (π z) = 0
  · rw [hz, mul_zero]
  rw [hOne z (hR (subset_closure hz)), Complex.ofReal_one, one_mul]

theorem graph_covered (x : ActualOperator.H Γ × ActualOperator.H Γ) (hx : x ∈ compactCoreGraph Γ) :
    ∃ (N : ℕ) (p : Pair N), descend Γ p = x := by
  obtain ⟨u, v, hu, hv, hs, hd, he, he'⟩ := (compactCoreGraph_mem_iff Γ x).mp hx
  obtain ⟨N, p, hu'⟩ := exists_test Γ u hu hs
  have hv' : period Γ p.val.2 = v := by
    funext q
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
    rw [← (period_expression Γ p z).2, hu', hd]
  exact ⟨N, p, Prod.ext
    (((memLp_period Γ p.val.1.continuous p.property.1).toLp_congr
       hu.2 (EventuallyEq.of_eq hu')).trans he)
    (((memLp_period Γ p.val.2.continuous p.property.2.1).toLp_congr
       hv (EventuallyEq.of_eq hv')).trans he')⟩

end WP.V5.Task2.CriticalMoving.Joint.TestPlane
