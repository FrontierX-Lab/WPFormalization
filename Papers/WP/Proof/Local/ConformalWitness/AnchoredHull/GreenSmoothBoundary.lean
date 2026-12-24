import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenRegularBoundary
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-! Smoothness of the exact original regular Green domain, stated in
the signed defining-function form of a smooth boundary. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

open Set Filter InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

/-- A smooth boundary on the original quotient has a smooth signed
defining function in the genuine upper-half-plane coordinates at each
point of its frontier. -/
def HasNativeSmoothBoundary (Γ : Subgroup SL(2, ℝ)) (D : Set (OrbitSurface Γ)) : Prop :=
  ∀ z : ℍ, OrbitSurface.projection Γ z ∈ frontier D →
    ∃ (W : Set ℂ) (g : ℂ → ℝ), IsOpen W ∧ (z : ℂ) ∈ W ∧ ContDiffOn ℝ (⊤ : ENat) g W ∧
      g (z : ℂ) = 0 ∧ fderiv ℝ g (z : ℂ) ≠ 0 ∧
      ∀ w : ℍ, (w : ℂ) ∈ W → (OrbitSurface.projection Γ w ∈ D ↔ 0 < g (w : ℂ))

/-- Every positive regular Green superlevel has a genuine C∞ signed
boundary on the original quotient. -/
theorem actual_green_regular_superlevel_has_smooth_boundary
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (o : OrbitSurface Γ) (ho : o ∈ U)
    (u : OrbitSurface Γ → ℝ) (hCont : ContinuousOn u (closure U \ {o}))
    (hBoundary : ∀ q ∈ frontier U, u q = 0)
    (hPole : Tendsto u (𝓝[≠] o) atTop)
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (t : ℝ) (ht : 0 < t) (hReg : GreenRegularLevel Γ U o u t) :
    HasNativeSmoothBoundary Γ (positiveGreenSuperlevel U o u t) := by
  intro z hz
  rw [actual_green_regular_level_eq_frontier Γ U hU o ho u hCont hBoundary hPole t ht hReg] at hz
  let O := U \ {o}
  let W := UpperHalfPlane.coe '' (OrbitSurface.projection Γ ⁻¹' O)
  let F := realComplexLift Γ u
  let g (w : ℂ) := F w - t
  have hO : IsOpen O := hU.sdiff isClosed_singleton
  have hW : IsOpen W := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
    (hO.preimage (OrbitSurface.continuous_projection Γ))
  have hS : ContDiffOn ℝ (⊤ : ENat) g W := by
    rintro _ ⟨w, hw, rfl⟩
    exact ((HarmonicAt.analyticAt (hHarmonic w hw)).contDiffAt.sub contDiffAt_const).contDiffWithinAt
  have hZero : g (z : ℂ) = 0 := by
    change realComplexLift Γ u (z : ℂ) - t = 0
    rw [realComplexLift_projection, hz.2, sub_self]
  have hSmo : DifferentiableAt ℝ F (z : ℂ) :=
    (hHarmonic z hz.1).1.differentiableAt (by norm_num)
  have hD : HasFDerivAt g (fderiv ℝ F (z : ℂ)) (z : ℂ) := by
    change HasFDerivAt (F - fun _ : ℂ => t) (fderiv ℝ F (z : ℂ)) (z : ℂ)
    simpa only [sub_zero] using hSmo.hasFDerivAt.sub (hasFDerivAt_const t (z : ℂ))
  refine ⟨W, g, hW, ⟨z,hz.1,rfl⟩, hS, hZero, hD.fderiv.symm ▸ hReg z hz.1 hz.2, ?_⟩
  intro w hw
  obtain ⟨v, hv, hvw⟩ := hw
  have hEq : v = w := UpperHalfPlane.coe_injective hvw
  have hwO : OrbitSurface.projection Γ w ∈ O := hEq ▸ hv
  change (OrbitSurface.projection Γ w ∈ U ∧ (OrbitSurface.projection Γ w = o ∨
    t < u (OrbitSurface.projection Γ w))) ↔ 0 < (realComplexLift Γ u (w : ℂ)) - t
  rw [realComplexLift_projection, sub_pos]
  exact ⟨fun h => h.2.resolve_left hwO.2, fun h => ⟨hwO.1, Or.inr h⟩⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
