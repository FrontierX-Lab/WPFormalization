import Papers.WP.Proof.Geometry.ActualCuspClassAreaBoundary
import Papers.WP.Proof.Geometry.HyperbolicPositiveLength
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedEscapingEndCatalogue

/-! Short peripheral displacements force the image primitive to remain parabolic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped MatrixGroups UpperHalfPlane Topology ENNReal ContDiff Manifold
open Filter MeasureTheory Set
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
namespace Holonomy.Goldman.Periods.Filling.Developing
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open Axial Axial.Classification Axial.AxisClassification
variable {Γ Δ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
   [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

def ContractsEnds (F : ℍ ≃ₜ ℍ) (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] : Prop :=
  ∀ (c : ParabolicCuspClass Γ) (ε : ℝ), 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℍ, dist z ((cuspClassPrimitive Γ c).val • z) < 2 * δ →
      dist (F z) (F ((cuspClassPrimitive Γ c).val • z)) < 2 * ε

omit [DiscreteTopology Δ] in
theorem primitive_image (F : ℍ ≃ₜ ℍ) (e : Γ ≃* Δ)
    (hF : ∀ (a : Γ) z, F (a • z) = e a • F z) (h : ContractsEnds F Γ)
    (c : ParabolicCuspClass Γ) : e (cuspClassPrimitive Γ c).val ∈ primitiveParabolics Δ := by
  let a := (cuspClassPrimitive Γ c).val
  have ha : a ∈ primitiveParabolics Γ := (cuspClassPrimitive Γ c).property
  refine ⟨fun H => ha.1 (e.injective (H.trans (map_one e).symm)), ?_, ?_⟩
  · refine le_antisymm ?_ (FreeLoops.abs_trace_ge_two Δ (e a))
    by_contra! hA
    let A := (e a : SL(2, ℝ))
    have ht := translationLength_pos A hA
    obtain ⟨δ, hd, H⟩ := h c _ (half_pos ht)
    obtain ⟨_, z, hz, _⟩ := cuspRegion_nonempty Γ (min δ (1 / 4))
      (lt_min hd (by norm_num)) (min_le_right _ _) a ha
    have hx := H z (lt_of_lt_of_le hz (by gcongr; exact min_le_left _ _))
    rw [hF, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hx
    exact hx.not_ge (translationLength_le_displacement A (F z))
  · intro b m hm hbm
    apply ha.2.2 (e.symm b) m hm
    apply e.injective
    rwa [map_pow, e.apply_symm_apply]

end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
