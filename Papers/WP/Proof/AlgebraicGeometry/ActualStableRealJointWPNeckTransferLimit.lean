import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCentreExpansion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBasedPlane

/-! An expanding transfer converges after a simultaneous change by a target deck transformation. -/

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

include hu hv in
theorem transfer_limit (t : Fin n) (hf : Expanding h l u v ψ F) :
    ∃ (p : γ ≃* γ) (U : ℍ → ℍ), ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ U ∧
      (∀ a z, U (τ.val.hom a • z) = υ.val.hom (p a) • U z) ∧
      ∀ᶠ j in L, ∃ d : γ, ∀ a : γ, p a = d * ψ j a * d⁻¹ := by
  obtain ⟨G, q, hg, hc, he⟩ := centre_expansion h l ψ F hf
  obtain ⟨x, hx⟩ := centre_compact h l hu hv q G t hg hc
  have hs (a : γ) : ∃ b : γ, ∀ᶠ j in L, q j a = b := by
    obtain ⟨b, hb⟩ := expanding_movers h l hu q G hg a
    exact word_stable h l hv hx (fun j => q j a) hb
  obtain ⟨p, hp⟩ := automorphism_stable h l q hs
  obtain ⟨U, hU, hlim⟩ := based_plane_limit l G (fun K hk => (hg K hk).mono fun _ a => a.1)
    (isCompact_closedBall x 1) (hx.eventually (closedBall_mem_nhds x (by norm_num)))
  refine ⟨p, U, hU, ?_, ?_⟩
  · intro a z
    let w := τ.val.hom a • z
    have hw : Tendsto (fun j => (u j).val.hom a • z) L (𝓝 w) :=
      ((((continuous_representation_evaluation _ a).comp continuous_subtype_val).tendsto τ).comp
        hu).smul tendsto_const_nhds
    have hy : Tendsto (fun j => (v j).val.hom (p a) • G j z) L (𝓝 (υ.val.hom (p a) • U z)) :=
      ((((continuous_representation_evaluation _ (p a)).comp continuous_subtype_val).tendsto
        υ).comp hv).smul (hlim tendsto_const_nhds)
    apply tendsto_nhds_unique (hlim hw)
    refine hy.congr' ?_
    filter_upwards [hg _ ((isCompact_closedBall w 1).insert z), hp,
      hw.eventually (closedBall_mem_nhds w (by norm_num : (0 : ℝ) < 1))] with j hj hm hk
    exact (hm ▸ (hj.2 a z (mem_insert _ _) (mem_insert_of_mem _ hk))).symm
  · filter_upwards [hp] with j hj
    rw [← hj]
    exact he j


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
