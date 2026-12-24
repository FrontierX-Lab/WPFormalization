import Papers.WP.Proof.Geometry.HyperbolicLiftVariation
import Papers.WP.Proof.Geometry.HyperbolicPrimitivePeriod
import Papers.WP.Proof.External.ShortLoopStraighteningGeometry
import Mathlib.Topology.Homotopy.Lifting

noncomputable section

open scoped UpperHalfPlane MatrixGroups
open Set
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Geometry.HyperbolicModel.FreeLoops

open Axial Axial.Classification PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Any actual loop lift with deck endpoint γ gives the actual displacement
infimum as a lower bound on the original ClosedLoop.length. -/
theorem translationLength_le_loop_length (f : ClosedLoop (OrbitSurface Γ))
    (F : C(unitInterval, ℍ)) (hF : OrbitSurface.projection Γ ∘ F = f.map)
    (γ : Γ) (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) :
    ENNReal.ofReal (translationLength γ) ≤ f.length := by
  calc
    ENNReal.ofReal (translationLength γ) ≤ edist (F 0) (F 1) := by
      rw [hγ, edist_dist]
      exact ENNReal.ofReal_le_ofReal (translationLength_le_displacement γ (F 0))
    _ ≤ eVariationOn (OrbitSurface.projection Γ ∘ F) univ :=
      edist_le_projected_variation Γ F
    _ = f.length := by rw [hF]; rfl

/-- Lifting a literal free homotopy transports the original deck endpoint
along its moving lifted basepoint. No conjugacy theorem is assumed. -/
theorem exists_lift_of_freelyHomotopic (f g : ClosedLoop (OrbitSurface Γ))
    (h : f.FreelyHomotopic g) (F : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map) (γ : Γ)
    (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) :
    ∃ G : C(unitInterval, ℍ), OrbitSurface.projection Γ ∘ G = g.map ∧
      G 1 = (γ : SL(2, ℝ)) • G 0 := by
  obtain ⟨H⟩ := h
  have hzero (s : unitInterval) : H.toContinuousMap (0, s) =
      OrbitSurface.projection Γ (F s) :=
    (H.apply_zero s).trans (congrFun hF s).symm
  obtain ⟨G, hG, hGγ⟩ := exists_endpoint_preserving_homotopy_lift Γ H.toContinuousMap
    (fun t => H.prop t) F hzero γ hγ
  exact ⟨G, funext (fun s => (hG s).trans (H.apply_one s)), hGγ⟩

/-- The actual translation-length bound holds for every freely homotopic
continuous closed loop, including loops of infinite length. -/
theorem translationLength_le_freelyHomotopic_length (f g : ClosedLoop (OrbitSurface Γ))
    (h : f.FreelyHomotopic g) (F : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map) (γ : Γ)
    (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) :
    ENNReal.ofReal (translationLength γ) ≤ g.length := by
  obtain ⟨G, hG, hGγ⟩ := exists_lift_of_freelyHomotopic Γ f g h F hF γ hγ
  exact translationLength_le_loop_length Γ g G hG γ hGγ

end WP.Geometry.HyperbolicModel.FreeLoops
