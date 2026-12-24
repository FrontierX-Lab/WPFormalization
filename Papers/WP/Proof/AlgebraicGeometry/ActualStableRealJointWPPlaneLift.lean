import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPUnfill

/-! Analytic quotient maps lift to analytic maps of the plane. -/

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

theorem plane_analytic {H : OrbitSurface Γ → OrbitSurface Δ}
    (hh : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H) {F : ℍ → ℍ}
    (hf : Continuous F) (he : ∀ z, π₁ (F z) = H (π₀ z)) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F := by
  intro z
  let l := OrbitSurface.localInverse Δ (F z)
  have hs : π₁ (F z) ∈ l.source :=
    (OrbitSurface.projection_isCoveringMap Δ).isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have ht : F z ∈ l.target :=
    (OrbitSurface.projection_isCoveringMap Δ).isLocalHomeomorph.self_mem_localInverseAt_target
  have h := OrbitSurface.analyticAt_localInverse Δ (F z) hs
  apply (h.comp_of_eq ((hh.comp (OrbitSurface.analytic_projection Γ)) z)
    (he z).symm).congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually (l.open_target.mem_nhds ht)] with w hw
  change F w = l (H (π₀ w))
  rw [← he]
  have hh' := l.right_inv hw
  rw [show l.symm = π₁ from OrbitSurface.localInverse_symm Δ (F z)] at hh'
  exact hh'.symm

theorem mobius_lift (H : OrbitSurface Γ ≃ₜ OrbitSurface Δ)
    (hh : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H) (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω H.symm) :
    ∃ (A : SL₂) (e : Γ ≃* Δ), (∀ z : ℍ, π₁ (A • z) = H (π₀ z)) ∧
      ∀ (b : Γ) (z : ℍ), A • (b • z) = e b • (A • z) := by
  obtain ⟨y, hy⟩ := OrbitSurface.projection_surjective Δ (H (π₀ UpperHalfPlane.I))
  obtain ⟨F, e, _, he, hb⟩ :=
    BorderedSource.original_SL_quotients_homeomorph_lift Γ Δ H UpperHalfPlane.I y hy
  have hi' (z : ℍ) : π₀ (F.symm z) = H.symm (π₁ z) := by
    apply H.injective
    rw [← he, F.apply_symm_apply, H.apply_symm_apply]
  obtain ⟨A, ha⟩ := Physical.Disc.half_plane_rigidity F (plane_analytic Γ Δ hh F.continuous he)
    (plane_analytic Δ Γ hi F.symm.continuous hi')
  exact ⟨A, e, fun z => by rw [← ha]; exact he z, fun b z => by rw [← ha, ← ha]; exact hb b z⟩

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
