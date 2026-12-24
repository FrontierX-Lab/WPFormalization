import Papers.WP.Proof.Geometry.NativeCoherentLift.CompactNativeDirichlet
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.DirectMetric

/-! The actual closed native Dirichlet cell projects onto the whole
original projective quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WindowGroup
open WP.V5.Local.ConformalWitness.CompactTopology
open WP.V5.Stage1.NativeQuotient

theorem native_closed_dirichlet_projection_surjective
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ) :
    Function.Surjective (fun x : nativeClosedDirichlet Γ =>
      projection (nativeSurfaceGroup Γ hTF) x.val) := by
  let S := nativeSurfaceGroup Γ hTF
  let z := UpperHalfPlane.I
  intro p
  obtain ⟨x, rfl⟩ := projection_surjective S p
  obtain ⟨b, hb⟩ := exists_orbitDistance_eq_dist S z x
  let a : Γ := b
  have ha : orbitDistance S z x = dist z (a • x) := hb
  have haC : a • x ∈ nativeClosedDirichlet Γ := by
    intro d
    have hMin : orbitDistance S z x ≤ dist z ((d⁻¹ * a) • x) :=
      Metric.infDist_le_dist_of_mem (MulAction.mem_orbit _ _)
    have hMove : (d : PSL2) • ((d⁻¹ * a) • x) = a • x := by
      change d • ((d⁻¹ * a) • x) = a • x
      rw [mul_smul, smul_inv_smul]
    calc
      dist (a • x) z = dist z (a • x) := dist_comm _ _
      _ ≤ dist z ((d⁻¹ * a) • x) := ha ▸ hMin
      _ = dist (d • z) (a • x) := by
        rw [← hMove]
        exact ((isometry_smul ℍ (d : PSL2)).dist_eq z ((d⁻¹ * a) • x)).symm
      _ = dist (a • x) (d • z) := dist_comm _ _
  exact ⟨⟨a • x, haC⟩, projection_smul S a x⟩

end WP.V5.Stage1.CoherentLift
