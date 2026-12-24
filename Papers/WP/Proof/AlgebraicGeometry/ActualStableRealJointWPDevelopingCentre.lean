import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingPrimitive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeepTail

/-! Equivariant development extends continuously to the prescribed named cusp. -/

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

open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk

local notation "clΓ" => Quotient.mk (parabolicCuspSetoid Γ)
local notation "clΔ" => Quotient.mk (parabolicCuspSetoid Δ)

theorem centre_image (F : ℍ ≃ₜ ℍ) (e : Γ ≃* Δ)
    (hF : ∀ (a : Γ) z, F (a • z) = e a • F z) (h : ContractsEnds F Γ)
    (a : primitiveParabolics Γ) (b : primitiveParabolics Δ) (hb : e a.val = b.val) :
    let c := clΓ a
    let u : primitiveParabolics Δ :=
      ⟨e (cuspClassPrimitive Γ c).val, primitive_image F e hF h c⟩
    clΔ u = clΔ b := by
  intro c u
  obtain ⟨x, hx⟩ := (parabolicCuspClass_eq_iff Γ (cuspClassPrimitive Γ c) a).mp
    (Quotient.out_eq c)
  apply (parabolicCuspClass_eq_iff Δ u b).mpr
  refine ⟨e x, ?_⟩
  rw [← hb]
  rcases hx with H | H
  · left
    rw [H, map_mul, map_mul, map_inv]
  · right
    rw [H, map_mul, map_mul, map_inv, map_inv]

theorem centre_limit (F : ℍ ≃ₜ ℍ) (e : Γ ≃* Δ)
    (hF : ∀ (a : Γ) z, F (a • z) = e a • F z) (h : ContractsEnds F Γ)
    (a : primitiveParabolics Γ) (b : primitiveParabolics Δ) (hb : e a.val = b.val)
    (f : FilledPoint Γ → FilledPoint Δ)
    (hf : ∀ z, f (oldPoint Γ (OrbitSurface.projection Γ z)) =
      oldPoint Δ (OrbitSurface.projection Δ (F z)))
    (he : f (newPoint Γ (clΓ a)) = newPoint Δ (clΔ b)) :
    ContinuousAt f (newPoint Γ (clΓ a)) := by
  let c := clΓ a
  intro U hu
  rw [he] at hu
  obtain ⟨d, hd, _, hdU⟩ := (tail_basis Δ _ U).mp hu
  obtain ⟨r, hr, hR⟩ := h c d hd
  let t := min r (fillCut / 2)
  apply (tail_basis Γ c (f ⁻¹' U)).mpr
  refine ⟨t, lt_min hr (half_pos fillCut_pos),
    (min_le_right _ _).trans_lt (half_lt_self fillCut_pos), ?_⟩
  rw [cuspClassRegionAt_representative]
  rintro _ (⟨_, ⟨z, hz, rfl⟩, rfl⟩ | hx)
  · rw [mem_preimage, hf]
    apply hdU
    rw [← centre_image F e hF h a b hb, cuspClassRegionAt_mk]
    refine Or.inl ⟨_, ⟨F z, ?_, rfl⟩, rfl⟩
    change dist (F z) (e (cuspClassPrimitive Γ c).val • F z) < 2 * d
    rw [← hF]
    exact hR z (lt_of_lt_of_le hz (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)))
  · rw [mem_preimage, mem_singleton_iff.mp hx, he]
    exact hdU (Or.inr rfl)

end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
