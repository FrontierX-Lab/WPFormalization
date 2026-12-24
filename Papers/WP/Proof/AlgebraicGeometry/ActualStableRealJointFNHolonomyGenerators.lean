import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHolonomyAxis

/-! Use the exact amalgam and HNN universal properties to propagate regularity to every word. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem sep_generate {Γ : SurfaceGroup} {a : PSLAxis Γ} {U : CutSides a}
    (h : SeparatingPresentation.{0} U) (K : Subgroup (Deck Γ))
    (hl : componentStabilizer a U.left ≤ K)
    (hr : componentStabilizer a U.right ≤ K) : ∀ g : Deck Γ, g ∈ K := by
  let L := componentStabilizer a U.left
  let R := componentStabilizer a U.right
  obtain ⟨f,hf,_⟩ := h.2 K (Subgroup.inclusion hl) (Subgroup.inclusion hr)
    (fun _ => rfl)
  have he : K.subtype.comp f = MonoidHom.id _ :=
    (h.2 (Deck Γ) L.subtype R.subtype (fun _ => rfl)).unique
      ⟨fun v => congrArg Subtype.val (hf.1 v),fun v => congrArg Subtype.val (hf.2 v)⟩
      ⟨fun _ => rfl,fun _ => rfl⟩
  intro g
  have hg : (f g).val = g := DFunLike.congr_fun he g
  rw [← hg]
  exact (f g).property

theorem hnn_generate {Γ : SurfaceGroup} {a : PSLAxis Γ} {U : CutSides a}
    {V' : NonseparatingSides U} (h : NonseparatingPresentation.{0} V')
    (K : Subgroup (Deck Γ)) (hl : componentStabilizer a U.left ≤ K)
    (ht : V'.stableLetter ∈ K) : ∀ g : Deck Γ, g ∈ K := by
  let L := componentStabilizer a U.left
  obtain ⟨f,hf,_⟩ := h K (Subgroup.inclusion hl) ⟨_,ht⟩ (fun _ => Subtype.ext rfl)
  have he : K.subtype.comp f = MonoidHom.id _ :=
    (h (Deck Γ) L.subtype V'.stableLetter (fun _ => rfl)).unique
      ⟨congrArg Subtype.val hf.1,fun v => congrArg Subtype.val (hf.2 v)⟩
      ⟨rfl,fun _ => rfl⟩
  intro g
  have hg : (f g).val = g := DFunLike.congr_fun he g
  rw [← hg]
  exact (f g).property

def regularWords (u : E → Raw) (x : E) : Subgroup (Deck G.val) where
  carrier := {w | Liftable (fun z => (u z).val.hom w) x}
  one_mem' := (Liftable.const 1).congr (Eventually.of_forall fun z =>
    ((u z).val.hom.map_one).symm)
  mul_mem' := by
    intro a b ha hb
    exact (Liftable.mul ha hb).congr (Eventually.of_forall fun z =>
      ((u z).val.hom.map_mul a b).symm)
  inv_mem' := by
    intro a ha
    exact (Liftable.inv ha).congr (Eventually.of_forall fun z =>
      (map_inv (u z).val.hom a).symm)

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
