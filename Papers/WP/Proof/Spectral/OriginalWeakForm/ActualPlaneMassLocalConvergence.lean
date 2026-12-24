import Papers.WP.Proof.Spectral.OriginalWeakForm.PlaneProjectionDomination
import Papers.WP.Proof.Spectral.OriginalWeakForm.BoundedL2Pullback
import Papers.WP.Proof.Spectral.OriginalWeakForm.LocalWeakGradientClosure

/-! The actual quotient `L²` limit has the same strong `L²` limit on
any compact subset of the original real-coordinate lift. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.OriginalWeakForm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.Stage1.FermiCollar.ClassicalTargets

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 800000 in
/-- Strong quotient `L²` convergence descends to the original local mass
of the upper half-plane lift, with no finite-area requirement. -/
theorem localL2Tendsto_planeLift (F : ℕ → ActualPDE.Surface Γ → ℂ) (f : ActualPDE.Surface Γ → ℂ)
    (hF : ∀ n, MemLp (F n) 2 (ActualPDE.surfaceArea Γ)) (hf : MemLp f 2 (ActualPDE.surfaceArea Γ))
    (hT : Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (hf.toLp f))) :
    LocalL2Tendsto upperPlane (fun n => planeLift Γ (F n)) (planeLift Γ f) := by
  intro K hK hKU
  obtain ⟨C,hC⟩ := map_planeProjection_compact_le Γ hK hKU
  obtain ⟨hP,hfP,hTP⟩ := boundedPullback_tendstoLp (planeProjection Γ)
    (measurable_planeProjection Γ) C hC F f hF hf hT
  have hEq (u : ActualPDE.Surface Γ → ℂ) : u ∘ planeProjection Γ =ᵐ[volume.restrict K] planeLift Γ u :=
    (ae_restrict_mem hK.measurableSet).mono fun p hp => (planeLift_eq_planeProjection Γ (hKU hp)).symm
  let hF' (n : ℕ) := (hP n).ae_eq (hEq (F n))
  let hf' := hfP.ae_eq (hEq f)
  have hfE : hfP.toLp (f ∘ planeProjection Γ) = hf'.toLp (planeLift Γ f) :=
    MemLp.toLp_congr hfP hf' (hEq f)
  have hFE (n : ℕ) : (hP n).toLp (F n ∘ planeProjection Γ) = (hF' n).toLp (planeLift Γ (F n)) :=
    MemLp.toLp_congr (hP n) (hF' n) (hEq (F n))
  refine ⟨hF', hf', ?_⟩
  rw [← hfE]
  exact hTP.congr hFE

end WP.V5.Spectral.OriginalWeakForm
