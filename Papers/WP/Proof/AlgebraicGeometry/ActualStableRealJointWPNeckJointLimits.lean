import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTransferLimit

/-! Normalize the inverse limit to use exactly the inverse of the forward deck isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicDirichlet Axial Axial.Classification Axial.AxisClassification
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
variable {Γ Λ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]

open WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG
local notation "o" => UpperHalfPlane.I

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "γ" => Deck (Subtype.val (actualWPReference g n h))
local notation "Raw" => BorderedWP.MarkedRepresentation P₀ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)

variable {I : Type} (l : Ultrafilter I) {u : I →
    BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    {τ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    (hu : Tendsto u (l : Filter I) (𝓝 τ))
local notation "L" => (l : Filter I)

variable {v : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    {υ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    (hv : Tendsto v (l : Filter I) (𝓝 υ))
    (ψ : I → Deck (actualWPReference g n h).val ≃* Deck (actualWPReference g n h).val)
    (F : I → ℍ → ℍ)

theorem align_inverse {p q φ : γ ≃* γ} {d e : γ}
    (hp : ∀ a, p a = d * φ a * d⁻¹)
    (hq : ∀ b, q b = e * φ.symm b * e⁻¹) (τ υ : Raw)
    (V : ℍ → ℍ) (hv : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ V)
    (hk : ∀ b z, V (υ.val.hom b • z) = τ.val.hom (q b) • V z) :
    ∃ W : ℍ → ℍ, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ W ∧
      ∀ b z, W (υ.val.hom b • z) = τ.val.hom (p.symm b) • W z := by
  let x := (φ.symm d)⁻¹ * e⁻¹
  have hi (b : γ) : p.symm b = x * q b * x⁻¹ := by
    apply p.injective
    rw [p.apply_symm_apply, hp, hq]
    simp only [x, map_mul, map_inv, MulEquiv.apply_symm_apply]
    group
  let A := (lift τ x : SL₂)
  have ha : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : ℍ => A • z) :=
    UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ A) (by simp)
  refine ⟨_, ha.comp hv, fun b z => ?_⟩
  simp only [Function.comp_apply, A, lift_smul, hk, hi, map_mul, map_inv, mul_smul,
    inv_smul_smul]

include hu hv in
theorem joint_limits (t : Fin n) (G : I → ℍ → ℍ)
    (hp : ∀ᶠ j in L, ∀ i, ∃ d : γ, ψ j ((P₀).generator i) = d * (P₀).generator i * d⁻¹)
    (hf : Expanding h l u v ψ F) (hg : Expanding h l v u (fun j => (ψ j).symm) G) :
    ∃ (p : γ ≃* γ) (U V : ℍ → ℍ),
      (∀ i, ∃ d : γ, p ((P₀).generator i) = d * (P₀).generator i * d⁻¹) ∧
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ U ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ V ∧
      (∀ a z, U (τ.val.hom a • z) = υ.val.hom (p a) • U z) ∧
      ∀ b z, V (υ.val.hom b • z) = τ.val.hom (p.symm b) • V z := by
  obtain ⟨p, U, hU, hu', h₁⟩ := transfer_limit h l hu hv ψ F t hf
  obtain ⟨q, W, hW, hw', h₂⟩ := transfer_limit h l hv hu _ G t hg
  obtain ⟨j, hj, ⟨d, hd⟩, e, he⟩ := (hp.and (h₁.and h₂)).exists
  obtain ⟨V, hV, hv'⟩ := align_inverse h hd he τ υ W hW hw'
  refine ⟨p, U, V, fun i => ?_, hU, hV, hu', hv'⟩
  obtain ⟨c, hc⟩ := hj i
  refine ⟨d * c, ?_⟩
  rw [hd, hc]
  group


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
