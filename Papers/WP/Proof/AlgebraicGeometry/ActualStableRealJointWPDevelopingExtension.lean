import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingCentre

/-! The labelled deck equivalence extends across all ends of the actual compact filling. -/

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
local notation "π₀" => OrbitSurface.projection Γ
local notation "π₁" => OrbitSurface.projection Δ

theorem extend_filling [CompactSpace (FilledPoint Γ)] [T2Space (FilledPoint Δ)]
    (F : ℍ ≃ₜ ℍ) (e : Γ ≃* Δ)
    (hF : ∀ (a : Γ) z, F (a • z) = e a • F z) (h : ContractsEnds F Γ)
    (H : OrbitSurface Γ ≃ₜ OrbitSurface Δ) (hH : ∀ z, π₁ (F z) = H (π₀ z))
    {n : ℕ} (σ : Fin n ≃ ParabolicCuspClass Γ) (τ : Fin n ≃ ParabolicCuspClass Δ)
    (ha : ∀ i, ∃ (a : primitiveParabolics Γ) (b : primitiveParabolics Δ),
      σ i = clΓ a ∧ τ i = clΔ b ∧ e a.val = b.val) :
    ∃ J : FilledPoint Γ ≃ₜ FilledPoint Δ,
      (∀ z, J (oldPoint Γ (π₀ z)) = oldPoint Δ (π₁ (F z))) ∧
      ∀ i, J (newPoint Γ (σ i)) = newPoint Δ (τ i) := by
  let f : FilledPoint Γ ≃ FilledPoint Δ := Equiv.sumCongr H.toEquiv (σ.symm.trans τ)
  have hf (z : ℍ) : f (oldPoint Γ (π₀ z)) = oldPoint Δ (π₁ (F z)) := by
    rw [hH]
    rfl
  have hc (i : Fin n) : f (newPoint Γ (σ i)) = newPoint Δ (τ i) := by
    change newPoint Δ (τ (σ.symm (σ i))) = _
    rw [σ.symm_apply_apply]
  have hcont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    rintro (p | c)
    · change ContinuousAt f (oldPoint Γ p)
      apply ((oldPoint_isOpenEmbedding Γ).continuousAt_iff (g := f) (x := p)).mp
      exact ((continuous_oldPoint Δ).comp H.continuous).continuousAt
    · change ContinuousAt f (newPoint Γ c)
      obtain ⟨i, rfl⟩ := σ.surjective c
      obtain ⟨a, b, hσ, hτ, hb⟩ := ha i
      rw [hσ]
      exact centre_limit F e hF h a b hb f hf (by rw [← hσ, ← hτ]; exact hc i)
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := f), hf, hc⟩

end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
