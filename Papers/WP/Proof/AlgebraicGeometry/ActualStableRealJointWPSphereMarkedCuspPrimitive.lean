import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPeripheralRange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingProjected
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedDeck

/-! Matching peripheral loops by the small horoball criterion. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open Function.Periodic
open scoped UpperHalfPlane Manifold

namespace Filling
open WP.Geometry.HyperbolicModel IsManifold


variable (Γ Δ : Subgroup SL₂) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
local notation "π₀" => OrbitSurface.projection Γ
local notation "π₁" => OrbitSurface.projection Δ


open Set Metric Developing
namespace CuspLoop


omit [DiscreteTopology Γ] in
theorem displacement_transport (H : ℍ ≃ₜ ℍ)
    (h : ∀ z w, π₁ (H z) = π₁ (H w) ↔ π₀ z = π₀ w)
    (a : primitiveParabolics Γ) (b : primitiveParabolics Δ)
    {r : ℝ} (hr : r ≤ 1 / 4) (z : ℍ)
    (hz : H z ∈ displacementRegion b.val r)
    (hz' : H (a.val • z) ∈ displacementRegion b.val r) :
    dist (H z) (H (a.val • z)) < 2 * r := by
  have hp : π₁ (H z) = π₁ (H (a.val • z)) :=
    (h _ _).mpr (OrbitSurface.projection_smul Γ a.val z).symm
  obtain ⟨p,hp⟩ := (OrbitSurface.projection_eq_iff Δ _ _).mp hp
  have hp' : (p : SL₂) • H z ∈ displacementRegion b.val r := hp.symm ▸ hz'
  obtain ⟨n,hn⟩ := parabolic_identification_is_power Δ b.val b.property.1
    b.property.2.1 b.property.2.2 r hr p _ hz hp'
  have hq : π₀ z = π₀ (H.symm (b.val • H z)) := by
    rw [← h,H.apply_symm_apply,OrbitSurface.projection_smul]
  obtain ⟨q,hq⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hq
  have he : ∀ t, H (q • t) = b.val • H t := by
    have hc : π₁ ∘ (fun t => H (q • t)) = π₁ ∘ (fun t => b.val • H t) := by
      funext t
      change π₁ (H (q • t)) = π₁ (b.val • H t)
      rw [OrbitSurface.projection_smul,h,OrbitSurface.projection_smul]
    refine congrFun ((OrbitSurface.projection_isCoveringMap Δ).eq_of_comp_eq
      (H.continuous.comp (isometry_smul ℍ (q : SL₂)).continuous)
      ((isometry_smul ℍ (b.val : SL₂)).continuous.comp H.continuous)
      hc z ?_)
    exact (H.toEquiv.eq_symm_apply.mp hq)
  have he' (m : ℤ) : H (q ^ m • z) = b.val ^ m • H z := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [add_comm, zpow_add,zpow_add,zpow_one,zpow_one,mul_smul,mul_smul,he,ih]
    | pred m ih =>
      rw [sub_eq_add_neg,add_comm,zpow_add,zpow_add,zpow_neg_one,zpow_neg_one,
        mul_smul,mul_smul,eq_inv_smul_iff,← he,
        smul_inv_smul,ih]
  have ha : a.val = q ^ n := by
    apply IsCancelSMul.right_cancel _ _ z
    apply H.injective
    rw [he',← hn,hp]
  rw [← hp,hn]
  rcases primitive_zpow_exponent q a.val a.property.1 a.property.2.2 n ha with h' | h'
  · rw [h',zpow_one]
    exact hz
  rw [h',zpow_neg_one]
  change H z ∈ displacementRegion ((b.val : SL₂)⁻¹) r
  rwa [displacementRegion_inv]

end CuspLoop
end Filling
end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
