import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlaneLift

/-! Pointed biholomorphisms of true fillings induce a single conjugacy of their decks. -/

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

theorem filled_rigidity (e : FilledPoint Γ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ FilledPoint Δ)
    (h : ∀ p, e (oldPoint Γ p) ∈ Set.range (oldPoint Δ))
    (k : ∀ p, e.symm (oldPoint Δ p) ∈ Set.range (oldPoint Γ)) :
    ∃ (A : SL₂) (B : Γ ≃* Δ), (∀ z : ℍ, oldPoint Δ (π₁ (A • z)) = e (oldPoint Γ (π₀ z))) ∧
      ∀ (b : Γ) (z : ℍ), A • (b • z) = B b • (A • z) := by
  have hf := restrictOld_analytic Γ Δ e.contMDiff h
  have hg := restrictOld_analytic Δ Γ e.symm.contMDiff k
  let H : OrbitSurface Γ ≃ₜ OrbitSurface Δ := {
    toFun := restrictOld Γ Δ e
    invFun := restrictOld Δ Γ e.symm
    left_inv := by
      intro p
      apply (oldPoint_isOpenEmbedding Γ).injective
      rw [restrictOld_eq Δ Γ k, restrictOld_eq Γ Δ h, e.symm_apply_apply]
    right_inv := by
      intro p
      apply (oldPoint_isOpenEmbedding Δ).injective
      rw [restrictOld_eq Γ Δ h, restrictOld_eq Δ Γ k, e.apply_symm_apply]
    continuous_toFun := hf.continuous
    continuous_invFun := hg.continuous }
  obtain ⟨A, B, he, hb⟩ := mobius_lift Γ Δ H hf hg
  exact ⟨A, B, fun z => by rw [he]; exact restrictOld_eq Γ Δ h _, hb⟩

end Filling

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
