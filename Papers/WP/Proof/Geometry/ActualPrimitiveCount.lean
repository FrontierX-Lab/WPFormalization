import Papers.WP.Proof.Geometry.ActualPacking
import Papers.WP.Proof.Critical.PrimitiveCount

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology ENNReal
open Set MeasureTheory
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.ActualSurface
open PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hf : OrbitSurface.area Γ univ ≠ ⊤)

/-- The existing conditional primitive-count argument now applies to the
actual complete finite-area quotient and its actual full primitive spectrum.
All original quotient, primitive, and packing interfaces are constructed. -/
theorem actual_short_card_bound (A L : ℝ)
    (hA : (OrbitSurface.area Γ univ).toReal ≤ A) :
    (shortClassesOfFiniteArea Γ hf L).card ≤ WP.Critical.PrimitivePacking.primitiveCountBound A L :=
  WP.Critical.PrimitivePacking.complete_short_card_bound
    (primitiveGeometryOfFiniteArea Γ hf) (packingClassicsOfFiniteArea Γ hf) A L hA

/-- The explicit count bound with the actual area normalization. -/
theorem actual_short_card_bound_area (L : ℝ) :
    (shortClassesOfFiniteArea Γ hf L).card ≤
      WP.Critical.PrimitivePacking.primitiveCountBound (OrbitSurface.area Γ univ).toReal L :=
  actual_short_card_bound Γ hf _ L le_rfl

/-- A uniform positive real bound, chosen before the actual discrete group,
for complete quotient surfaces of bounded actual area. This does not assume
or claim a genus/cusp identification or bordered-surface doubling theorem. -/
theorem uniform_actual_primitive_count (A L : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
      (hf : OrbitSurface.area Γ univ ≠ ⊤), (OrbitSurface.area Γ univ).toReal ≤ A →
      ((shortClassesOfFiniteArea Γ hf L).card : ℝ) ≤ C := by
  refine ⟨(WP.Critical.PrimitivePacking.primitiveCountBound A L : ℝ) + 1, by positivity, ?_⟩
  intro Γ _ _ hf hA
  have h := actual_short_card_bound Γ hf A L hA
  have hr : ((shortClassesOfFiniteArea Γ hf L).card : ℝ) ≤
      (WP.Critical.PrimitivePacking.primitiveCountBound A L : ℝ) := by exact_mod_cast h
  linarith

end WP.Geometry.HyperbolicModel.ActualSurface
