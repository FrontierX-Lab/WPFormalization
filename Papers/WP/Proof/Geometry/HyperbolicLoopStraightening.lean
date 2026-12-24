import Papers.WP.Proof.Geometry.HyperbolicFreeConjugacy
import Papers.WP.Proof.Geometry.HyperbolicAxisDeformation

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set
open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.FreeLoops

open Axial Axial.Classification Axial.Deformation PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Every literal original continuous closed loop has an actual lift and an
actual deck endpoint in the original group, obtained from the covering map. -/
theorem exists_deck_lift (f : ClosedLoop (OrbitSurface Γ)) :
    ∃ F : C(unitInterval, ℍ), ∃ γ : Γ,
      OrbitSurface.projection Γ ∘ F = f.map ∧ F 1 = (γ : SL(2, ℝ)) • F 0 := by
  obtain ⟨z, hz⟩ := OrbitSurface.projection_surjective Γ (f.map 0)
  let cov := OrbitSurface.projection_isCoveringMap Γ
  let F := cov.liftPath f.map z hz.symm
  have hF : OrbitSurface.projection Γ ∘ F = f.map := cov.liftPath_lifts f.map z hz.symm
  have he : OrbitSurface.projection Γ (F 0) = OrbitSurface.projection Γ (F 1) :=
    (congrFun hF 0).trans (f.closed.trans (congrFun hF 1).symm)
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he
  exact ⟨F, γ, hF, hγ.symm⟩

/-- A hyperbolic deck endpoint proves the original positive-free-homotopy-
length condition, without compactness, finite area, simplicity or primitivity. -/
theorem positiveHomotopyLength_of_hyperbolic_lift
    (f : ClosedLoop (OrbitSurface Γ)) (F : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map) (γ : Γ)
    (hγ : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hhyper : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) : f.PositiveHomotopyLength :=
  ⟨translationLength γ, Classification.translationLength_pos γ hhyper,
    fun g h => translationLength_le_unorientedFreelyHomotopic_length Γ f g h F hF γ hγ⟩

omit [DiscreteTopology Γ] in
/-- Any actual closed loop with a primitive hyperbolic deck endpoint admits
the actual classified primitive axis as a literal freely homotopic representative.
The homotopy is explicitly constructed upstairs using logarithmic height. -/
theorem freelyHomotopic_primitiveLoop_of_lift
    (f : ClosedLoop (OrbitSurface Γ)) (F : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map) (γ : Γ)
    (hγ : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hhyper : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hprimitive : ∀ δ : Γ, ∀ m : ℕ, 2 ≤ m → δ ^ m ≠ γ) :
    f.FreelyHomotopic (primitiveLoop Γ (PrimitiveAxisBridge.primitiveAxis Γ γ hhyper hprimitive)) := by
  refine ⟨{
    toFun := fun p => OrbitSurface.projection Γ (axisDeformation γ hhyper F p)
    continuous_toFun := (OrbitSurface.continuous_projection Γ).comp
      (axisDeformation γ hhyper F).continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_
  }⟩
  · intro t
    rw [axisDeformation_zero]
    exact congrFun hF t
  · intro t
    rw [axisDeformation_one]
    rfl
  · intro r
    change OrbitSurface.projection Γ (axisDeformation γ hhyper F (r, 0)) =
      OrbitSurface.projection Γ (axisDeformation γ hhyper F (r, 1))
    rw [axisDeformation_endpoints γ hhyper F hγ]
    exact (OrbitSurface.projection_smul Γ γ _).symm

end WP.Geometry.HyperbolicModel.FreeLoops
