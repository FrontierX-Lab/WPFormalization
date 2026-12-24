import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRestoreDisk
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnConnected
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskStabilizers

/-! All the returning words of a connected patch avoid the same marked cut. -/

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

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.CutTree
open WP.V5.Local.BasedCarrier
open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory
open scoped Pointwise
open Physical Physical.Surgery
variable {g n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    {D : ReferencePants R P g} (F : ClassicalFNCoordinates D 0) (i : Fin (WP.dimension g n))
    (ρ σ : BorderedWP.MarkedRepresentation P 0)
local notation "Γ" => markedImage ρ
local notation "ψ" => markedReferenceDeckEquiv ρ
local notation "a₀" => D.axis i
local notation "s₀" => D.sides i
local notation "Word" => Deck R.val

theorem inside_chamber {Λ : SurfaceGroup} (b : PSLAxis Λ) (S : CutSides b)
    (hb : InjOn (Representation.projection Λ ∘ b.axis) (Ico 0 b.period))
    {U : Set ℍ} (hu : IsPreconnected U) (hn : U.Nonempty) (ha : U ⊆ cutComplement b) :
    ∃ c : Deck Λ, (∀ d : Deck Λ, ∀ z ∈ U, (d : PSL2) • z ∈ U →
        c⁻¹*d*c ∈ FN.componentStabilizer b S.left) ∨
      (∀ d : Deck Λ, ∀ z ∈ U, (d : PSL2) • z ∈ U →
        c⁻¹*d*c ∈ FN.componentStabilizer b S.right) := by
  let cut := fun _ : Fin 1 => b
  let H := actualSingleCutComponentEquiv Λ b
  have hc : U ⊆ CutTree.cutOpen Λ cut := (singleton_physical_cutOpen Λ b).symm ▸ ha
  obtain ⟨w,hw⟩ := hn
  let w₀ : CutTree.CutPoint Λ cut := ⟨w,hc hw⟩
  let W : CutTree.Vertex Λ cut := ConnectedComponents.mk w₀
  have hs : U ⊆ CutTree.componentRegion Λ cut W := by
    rw [CutTree.componentRegion_eq_componentIn Λ cut W w₀ rfl]
    exact hu.subset_connectedComponentIn hw hc
  have hf (d : Deck Λ) (z : ℍ) (hz : z ∈ U) (h : (d : PSL2) • z ∈ U) : d • W = W := by
    have hp : (d : PSL2) • z ∈ CutTree.componentRegion Λ cut (d • W) := by
      change (d : PSL2) • z ∈ CutTree.componentRegion Λ cut (CutTree.componentAction Λ cut d W)
      rw [CutTree.componentRegion_move]
      exact mem_image_of_mem _ (hs hz)
    exact hp.2.symm.trans (hs h).2
  obtain ⟨_,_,_,_,hO,_,_⟩ := actual_single_cuff_tree_readout Λ b S hb
  rcases hO W with ⟨c,hc⟩|⟨c,hc⟩
  · refine ⟨c,Or.inl (fun d z hz hd => ?_)⟩
    rw [← actualSingleCutComponentEquiv_stabilizer Λ b S.left]
    change (c⁻¹*d*c) • (H S.left) = H S.left
    rw [mul_smul,mul_smul,hc,hf d z hz hd,← hc,inv_smul_smul]
  refine ⟨c,Or.inr (fun d z hz hd => ?_)⟩
  rw [← actualSingleCutComponentEquiv_stabilizer Λ b S.right]
  change (c⁻¹*d*c) • (H S.right) = H S.right
  rw [mul_smul,mul_smul,hc,hf d z hz hd,← hc,inv_smul_smul]

include F in
theorem realized_side :
    ∃ (b : PSLAxis (Γ)) (_ : CutSides b), b.deck = (ψ) (a₀).deck ∧
      InjOn (Representation.projection (Γ) ∘ b.axis) (Ico 0 b.period) := by
  let cut := fun _ : Fin 1 => (a₀)
  have hs : CutTree.IsSimpleCut R.val cut :=
    ⟨fun _ => D.simple i,fun j k h => (h (Subsingleton.elim j k)).elim⟩
  have hx := Holonomy.axial F ρ i
  obtain ⟨f,_,hf⟩ := ρ.property.marking
  obtain ⟨b,hb,hc⟩ := CutTree.exists_geometrically_transported_simple_axes
    R.val (Γ) cut hs (ψ) f hf (fun _ => hx)
  obtain ⟨S⟩ := actual_simple_psl_cuff_sides _ _ (hc.1 0)
  exact ⟨b 0,S,hb 0,hc.1 0⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
