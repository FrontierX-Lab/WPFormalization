import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingPrimitive
import Papers.WP.Proof.Geometry.ActualIdealCycleParabolic
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCuspEscapingCircuit

/-! Every target parabolic winds about a genuine source puncture. -/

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

open WP.V5.Local.BorderedWP.TraceCoordinates WP.V5.Local.ConformalWitness.CuspEscape

theorem pull_parabolic (F : ℍ ≃ₜ ℍ) (e : Γ ≃* Δ)
    (hF : ∀ (a : Γ) z, F (a • z) = e a • F z)
    (H : OrbitSurface Γ ≃ₜ OrbitSurface Δ)
    (hH : ∀ z, OrbitSurface.projection Δ (F z) = H (OrbitSurface.projection Γ z))
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (a : Γ) (ha : a ≠ 1)
    (ht : |Matrix.trace (e a : SL(2, ℝ)).val| = 2) : |Matrix.trace (a : SL(2, ℝ)).val| = 2 := by
  have hn : e a ≠ 1 := fun h => ha (e.injective (h.trans (map_one e).symm))
  obtain ⟨d, k, _, hd, htr, hp, _⟩ := exists_actual_parabolic_root Δ (e a) hn ht
  have hu : d ∈ primitiveParabolics Δ := by
    refine ⟨?_, htr, hp⟩
    intro h
    exact hn (hd.trans (by rw [h, one_pow]))
  obtain ⟨c, b, m, hm⟩ := marked_escaping_deck_has_source_cusp_power Γ Δ hf F H hH
    (e.symm d) d (by intro z; rw [hF, e.apply_symm_apply])
    (actual_primitive_parabolic_escaping_circuit Δ d hu)
  let u := (cuspClassPrimitive Γ c).val
  have he : a = b * u ^ (m * k : ℤ) * b⁻¹ := by
    have hh := congrArg e.symm hd
    rw [e.symm_apply_apply, map_pow, hm] at hh
    rw [hh, zpow_mul, zpow_natCast]
    exact (map_pow (MulAut.conj b) (u ^ m) k).symm
  obtain ⟨P, q, hq, hP⟩ := exists_nonzero_parabolic_frame Γ u (cuspClassPrimitive Γ c).property
  rw [he, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow]
  rw [show (b : SL(2, ℝ)) * (u : SL(2, ℝ)) ^ (m * k : ℤ) * (b : SL(2, ℝ))⁻¹ =
    inFrame (b : SL(2, ℝ))⁻¹ ((u : SL(2, ℝ)) ^ (m * k : ℤ)) by rw [inFrame, inv_inv],
    trace_inFrame]
  exact abs_trace_zpow_of_signed_frame P u q hq hP _

end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
