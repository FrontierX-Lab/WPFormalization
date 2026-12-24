import Papers.WP.Proof.Geometry.ActualCoreRationalHomology
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set CategoryTheory

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel WP.Topology.RationalHomology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Road-connectedness is inherited from the actual continuous surjective projection. -/
theorem pathConnectedSpace_actualOrbitSurface : PathConnectedSpace (OrbitSurface Γ) := by
  let : PathConnectedSpace ℍ := horizontalCoordinates.symm.pathConnectedSpace
  exact (OrbitSurface.projection_surjective Γ).pathConnectedSpace
    (OrbitSurface.continuous_projection Γ)

variable (hf : OrbitSurface.area Γ univ ≠ ⊤) (δ : ℝ) (hδ : 0 < δ) (hquarter : δ < 1 / 4)

theorem actualCoreRetractionAtDepth_surjective :
    Function.Surjective (actualCoreRetractionAtDepth Γ hf δ hδ hquarter) := by
  intro p
  exact ⟨p.val, actualCoreRetractionAtDepth_fixed Γ hf δ hδ hquarter p⟩

include hf hδ hquarter in
/-- This is the original depth-δ core, with its subtype topology. -/
theorem pathConnectedSpace_actualCoreAtDepth :
    PathConnectedSpace (deepParabolicTruncation Γ δ) := by
  let : PathConnectedSpace (OrbitSurface Γ) := pathConnectedSpace_actualOrbitSurface Γ
  exact (actualCoreRetractionAtDepth_surjective Γ hf δ hδ hquarter).pathConnectedSpace
    (actualCoreRetractionAtDepth Γ hf δ hδ hquarter).continuous

/-- The original surface has H₀=ℚ via the actual singular augmentation. -/
def actualOrbitRationalH0Iso : group (OrbitSurface Γ) 0 ≅ ModuleCat.of ℚ ℚ := by
  let : PathConnectedSpace (OrbitSurface Γ) := pathConnectedSpace_actualOrbitSurface Γ
  exact asIso ((TopCat.of (OrbitSurface Γ)).singularHomology₀ε (ModuleCat.of ℚ ℚ))

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
@[simp] theorem actualOrbitRationalH0Iso_hom :
    (actualOrbitRationalH0Iso Γ).hom =
      (TopCat.of (OrbitSurface Γ)).singularHomology₀ε (ModuleCat.of ℚ ℚ) := rfl

def actualCoreRationalH0Iso :
    group (deepParabolicTruncation Γ δ) 0 ≅ ModuleCat.of ℚ ℚ := by
  let : PathConnectedSpace (deepParabolicTruncation Γ δ) :=
    pathConnectedSpace_actualCoreAtDepth Γ hf δ hδ hquarter
  exact asIso ((TopCat.of (deepParabolicTruncation Γ δ)).singularHomology₀ε
    (ModuleCat.of ℚ ℚ))

@[simp] theorem actualCoreRationalH0Iso_hom :
    (actualCoreRationalH0Iso Γ hf δ hδ hquarter).hom =
      (TopCat.of (deepParabolicTruncation Γ δ)).singularHomology₀ε
        (ModuleCat.of ℚ ℚ) := rfl

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem finrank_actualOrbitRationalH0 : Module.finrank ℚ (group (OrbitSurface Γ) 0) = 1 := by
  rw [(actualOrbitRationalH0Iso Γ).toLinearEquiv.finrank_eq]
  exact Module.finrank_self ℚ

include hf hδ hquarter in
theorem finrank_actualCoreRationalH0 :
    Module.finrank ℚ (group (deepParabolicTruncation Γ δ) 0) = 1 := by
  rw [(actualCoreRationalH0Iso Γ hf δ hδ hquarter).toLinearEquiv.finrank_eq]
  exact Module.finrank_self ℚ

/-- The original canonical eighth-core version, on the same original Γ. -/
def actualEighthCoreRationalH0Iso :
    group (deepParabolicTruncation Γ (1 / 8)) 0 ≅ ModuleCat.of ℚ ℚ :=
  actualCoreRationalH0Iso Γ hf (1 / 8) (by norm_num) (by norm_num)

include hf in
theorem finrank_actualEighthCoreRationalH0 :
    Module.finrank ℚ (group (deepParabolicTruncation Γ (1 / 8)) 0) = 1 :=
  finrank_actualCoreRationalH0 Γ hf (1 / 8) (by norm_num) (by norm_num)

end WP.Geometry.HyperbolicCusps
