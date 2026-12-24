import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeepTail

/-! An equivariant Möbius map extends continuously when the two peripheral words agree. -/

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

open Metric Set WP.V5.Local.ConformalWitness.FiniteCuspCap

variable (f : FilledPoint Γ → FilledPoint Δ) (β : SL₂)
  (hf : ∀ z : ℍ, f (oldPoint Γ (OrbitSurface.projection Γ z)) = oldPoint Δ
    (OrbitSurface.projection Δ (β • z)))
local notation "end₀" a => newPoint Γ (Quotient.mk (parabolicCuspSetoid Γ) a)
local notation "end₁" b => newPoint Δ (Quotient.mk (parabolicCuspSetoid Δ) b)

include β hf in
theorem old_analytic (p : OrbitSurface Γ) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f (oldPoint Γ p) := by
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ p
  let l := OrbitSurface.localInverse Γ z
  have hl : π₀ z ∈ l.source :=
    (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have ho := unfill_analytic Γ (π₀ z)
  have hs := (OrbitSurface.analyticAt_localInverse Γ z hl).comp_of_eq ho
    (oldPartial_symm_oldPoint Γ _)
  have ht : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun u : ℍ => β • u) :=
    UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ β) (by simp)
  have hk := (oldPoint_analytic Δ).comp ((OrbitSurface.analytic_projection Δ).comp ht)
  apply ((hk _).comp _ hs).congr_of_eventuallyEq
  have ht' : (oldInclusionPartial Γ).target ∈ 𝓝 (oldPoint Γ (π₀ z)) :=
    (oldInclusionPartial Γ).open_target.mem_nhds (by
      rw [oldInclusionPartial_target]; exact mem_range_self _)
  have hm := ho.continuousAt.eventually
    (l.open_source.mem_nhds (by rw [oldPartial_symm_oldPoint]; exact hl))
  filter_upwards [ht', hm] with x hx hx'
  let v := (oldInclusionPartial Γ).symm x
  have hv : oldPoint Γ v = x := (oldInclusionPartial Γ).right_inv hx
  have hh : π₀ (l v) = v := by
    have h := l.left_inv hx'
    rw [show l.symm = π₀ from OrbitSurface.localInverse_symm Γ z] at h
    exact h
  change _ = oldPoint Δ (π₁ (β • l v))
  rw [← hf, hh, hv]

include β hf in
theorem centre_continuous (a : primitiveParabolics Γ) (b : primitiveParabolics Δ)
    (he : f (end₀ a) = end₁ b) (hd : ∀ z : ℍ, β • (a.val • z) = b.val • (β • z)) :
    ContinuousAt f (end₀ a) := by
  intro U hu
  rw [he] at hu
  obtain ⟨d, hd', hk, hU⟩ := (tail_basis Δ _ U).mp hu
  apply (tail_basis Γ _ (f ⁻¹' U)).mpr
  refine ⟨d, hd', hk, ?_⟩
  rintro _ (⟨_, ⟨z, hz, rfl⟩, rfl⟩ | h)
  · rw [Set.mem_preimage, hf]
    apply hU
    refine Or.inl ⟨_, ⟨β • z, ?_, rfl⟩, rfl⟩
    change dist (β • z) (b.val • (β • z)) < 2 * d
    rw [← hd, (isometry_smul ℍ β).dist_eq]
    exact hz
  · rw [Set.mem_preimage, mem_singleton_iff.mp h, he]
    exact hU (Or.inr rfl)

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
