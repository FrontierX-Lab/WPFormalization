import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.DomainLevelTransverse

/-! The original Green levels can serve as transverse anchor boundaries
for any test domain in (X.6). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

/-- For every smooth original test domain, almost every positive actual
Green level is regular and transverse to its original boundary. -/
theorem actual_green_ae_transverse_to_smooth_domain
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (D : Set (OrbitSurface Γ)) (hDS : HasNativeSmoothBoundary Γ D)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (o : OrbitSurface Γ) (ho : o ∈ U)
    (u : OrbitSurface Γ → ℝ) (hCont : ContinuousOn u (closure U \ {o}))
    (hBoundary : ∀ q ∈ frontier U, u q = 0) (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ)) :
    ∀ᵐ t : ℝ ∂volume, 0 < t →
      GreenRegularLevel Γ U o u t ∧ NativeBoundariesTransverse Γ D (positiveGreenSuperlevel U o u t) := by
  let S := UpperHalfPlane.coe '' (OrbitSurface.projection Γ ⁻¹' (U \ {o}))
  let F := realComplexLift Γ u
  have hS : IsOpen S := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
    ((hU.sdiff isClosed_singleton).preimage (OrbitSurface.continuous_projection Γ))
  have hF (z : ℂ) (hz : z ∈ S) : DifferentiableAt ℝ F z := by
    obtain ⟨w,hw,rfl⟩ := hz
    exact (hHarmonic w hw).1.differentiableAt (by norm_num)
  filter_upwards [actual_smooth_frontier_ae_transverse_to_scalar Γ D hDS S hS F hF,
    actual_green_ae_regular_level Γ U hU o u hHarmonic] with t ht hR hPos
  refine ⟨hR,?_⟩
  intro z hzD hzK
  have hz := (actual_green_regular_level_eq_frontier Γ U hU o ho u hCont hBoundary hPole t hPos hR).symm ▸ hzK
  have hzS : (z : ℂ) ∈ S := ⟨z,hz.1,rfl⟩
  have hzF : F (z : ℂ) = t := (realComplexLift_projection Γ u z).trans hz.2
  obtain ⟨W,a,hW,hzW,hA,ha0,hPair,hDef⟩ := ht z hzS hzD hzF
  let b (w : ℂ) := F w - t
  have hbD : HasFDerivAt b (fderiv ℝ F (z : ℂ)) (z : ℂ) := by
    change HasFDerivAt (F - fun _ : ℂ => t) (fderiv ℝ F (z : ℂ)) (z : ℂ)
    simpa only [sub_zero] using (hF _ hzS).hasFDerivAt.sub (hasFDerivAt_const t (z : ℂ))
  have hbC : ContDiffAt ℝ 1 b (z : ℂ) :=
    ((hHarmonic z hz.1).1.of_le (by norm_num)).sub contDiffAt_const
  refine ⟨W ∩ S,a,b,hW.inter hS,⟨hzW,hzS⟩,ha0,sub_eq_zero.mpr hzF,
    ((hA.contDiffAt (hW.mem_nhds hzW)).of_le (by simp)),hbC,
    hbD.fderiv.symm ▸ hPair,fun w hw => hDef w hw.1,?_⟩
  intro w hw
  obtain ⟨v,hv,hvw⟩ := hw.2
  have hwU : OrbitSurface.projection Γ w ∈ U \ {o} :=
    UpperHalfPlane.coe_injective hvw ▸ hv
  change (OrbitSurface.projection Γ w ∈ U ∧
    (OrbitSurface.projection Γ w = o ∨ t < u (OrbitSurface.projection Γ w))) ↔ 0 < F (w : ℂ) - t
  rw [sub_pos,show F (w : ℂ) = _ from realComplexLift_projection Γ u w]
  exact ⟨fun h => h.2.resolve_left hwU.2,fun h => ⟨hwU.1,Or.inr h⟩⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
