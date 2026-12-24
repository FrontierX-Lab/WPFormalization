import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBasedMobius
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusPick
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBasedAxis
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableCell

/-! Bidirectional equivariant holomorphic limits identify the labelled moduli points. -/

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

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "γ" => Deck (Subtype.val (actualWPReference g n h))
local notation "Raw" => BorderedWP.MarkedRepresentation P₀ 0

local notation "B₁" => Metric.ball (0 : ℂ) 1
local notation "I₀" => UpperHalfPlane.I

open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicArea
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.ParabolicCoreTailClassical


theorem moduli_of_bidirectional (_t : Fin n) (τ υ : Raw) (ψ : γ ≃* γ)
    (hp : ∀ i, ∃ d : γ, ψ ((P₀).generator i) = d * (P₀).generator i * d⁻¹)
    (U V : ℍ → ℍ)
    (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ U) (hv : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ V)
    (hp₁ : ∀ a z, U (τ.val.hom a • z) = υ.val.hom (ψ a) • U z)
    (hp₂ : ∀ b z, V (υ.val.hom b • z) = τ.val.hom (ψ.symm b) • V z) :
    BorderedWP.toModuli τ = BorderedWP.toModuli υ := by
  obtain ⟨x,y,hx,hy⟩ := bidirectional_segment h τ υ ψ U V hu hv hp₁ hp₂
  obtain ⟨T,hT⟩ := rigid_psl hu hx hy
  let K := (QuotientGroup.mk' _ : SL₂ →* PSL2) T
  have hK (z : ℍ) : U z = K • z := hT z
  have he (a : γ) : υ.val.hom (ψ a) = K * τ.val.hom a * K⁻¹ := by
    apply pslToIsometryHom_injective
    apply IsometryEquiv.ext
    intro z
    change υ.val.hom (ψ a) • z = (K * τ.val.hom a * K⁻¹) • z
    have hh := hp₁ a (K⁻¹ • z)
    rw [hK, hK,smul_inv_smul] at hh
    rw [mul_smul,mul_smul,hh]
  refine Quot.sound ((actualOrbitDictionary P₀ (completeMarking τ)
    (completeMarking υ)).mpr ⟨K⁻¹, ?_, ?_⟩)
  · intro x
    change x ∈ υ.val.hom.range ↔ K⁻¹ * x * (K⁻¹)⁻¹ ∈ τ.val.hom.range
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b,rfl⟩ := ψ.surjective a
      exact ⟨b,by rw [he]; group⟩
    rintro ⟨a,ha⟩
    exact ⟨ψ a,by rw [he,ha]; group⟩
  intro i
  obtain ⟨d,hd⟩ := hp i
  let e := ψ.symm d
  have hg : ψ (e⁻¹ * (P₀).generator i * e) = (P₀).generator i := by
    simp only [e,map_mul,map_inv,ψ.apply_symm_apply,hd]
    group
  refine ⟨e⁻¹,?_⟩
  change υ.val.hom ((P₀).generator i) = (K⁻¹)⁻¹ *
    (τ.val.hom e⁻¹ * τ.val.hom ((P₀).generator i) * (τ.val.hom e⁻¹)⁻¹) * K⁻¹
  have hs := he (e⁻¹ * (P₀).generator i * e)
  rw [hg,map_mul,map_mul,map_inv] at hs
  simpa only [map_inv,inv_inv] using hs

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
