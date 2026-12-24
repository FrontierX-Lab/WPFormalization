import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryMotion

/-! Descend a holomorphic developing quotient to the ordinary locus in the actual filling. -/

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

open WP.V5.Local.ConformalWitness.FilledComplex IsManifold
local notation "π₀" => OrbitSurface.projection Γ

theorem descend {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    (f : FilledPoint Γ → M) (g : ℍ → M)
    (hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g)
    (he : ∀ z, f (oldPoint Γ (π₀ z)) = g z) (p : OrbitSurface Γ) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f (oldPoint Γ p) := by
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ p
  let l := OrbitSurface.localInverse Γ z
  have hl : π₀ z ∈ l.source :=
    (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have ho := unfill_analytic Γ (π₀ z)
  have hs := (OrbitSurface.analyticAt_localInverse Γ z hl).comp_of_eq ho
    (oldPartial_symm_oldPoint Γ _)
  apply ((hg _).comp _ (hs.of_le (by simp))).congr_of_eventuallyEq
  have ht : (oldInclusionPartial Γ).target ∈ 𝓝 (oldPoint Γ (π₀ z)) :=
    (oldInclusionPartial Γ).open_target.mem_nhds (by
      rw [oldInclusionPartial_target]; exact mem_range_self _)
  have hm := ho.continuousAt.eventually
    (l.open_source.mem_nhds (by rw [oldPartial_symm_oldPoint]; exact hl))
  filter_upwards [ht, hm] with x hx hx'
  let v := (oldInclusionPartial Γ).symm x
  have hv : oldPoint Γ v = x := (oldInclusionPartial Γ).right_inv hx
  have hh : π₀ (l v) = v := by
    have h := l.left_inv hx'
    rw [show l.symm = π₀ from OrbitSurface.localInverse_symm Γ z] at h
    exact h
  change _ = g (l v)
  rw [← he, hh, hv]

end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
