import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHolonomyGenerators

/-! A smooth moving physical twist preserves all local matrix lifts. -/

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

def turn (u : Raw) (i : Fin d₀) (t : ℝ) : Raw :=
  (F.physicalTwists u i t).choose

theorem turn_eq (u : Raw) (i : Fin d₀) (t : ℝ) :
    BorderedWP.PhysicalTwistRelation D i u (turn F u i t) t :=
  (F.physicalTwists u i t).choose_spec.1

theorem turn_sides (u : Raw) (i : Fin d₀) (t : ℝ) (Q : SL₂)
    (hq : NormalizesImageAxis u.val (D.axis i).deck Q) :
    SeparatingTwistRelation (D.sides i) u.val (turn F u i t).val Q t := by
  obtain ⟨A,ha⟩ := turn_eq F u i t
  have h : SeparatingTwistRelation (D.sides i) u.val (turn F u i t).val A t := by
    rcases ha with h|⟨U,_,h⟩
    · exact h.2
    exact cut_side_readout_of_nonseparatingTwistRelation U _ _ _ _ h
  have he := actual_twist_translation_eq_of_normalizations A Q _ hq.1
    (h.1.2.symm.trans hq.2) t
  exact ⟨hq,h.2.1,fun v => by rw [← he,h.2.2 v]⟩

theorem turn_hnn (u : Raw) (i : Fin d₀) (t : ℝ) (Q : SL₂)
    (hq : NormalizesImageAxis u.val (D.axis i).deck Q) (U : NonseparatingSides (D.sides i)) :
    NonseparatingTwistRelation U u.val (turn F u i t).val Q t := by
  obtain ⟨A,h|⟨V',_,h⟩⟩ := turn_eq F u i t
  · exact (h.1.1 U.stableLetter U.sideImage).elim
  have he := actual_twist_translation_eq_of_normalizations A Q _ hq.1
    (h.1.2.symm.trans hq.2) t
  have ht := nonseparating_twist_change_stable_letter V' U
    (physical_nonseparating_stable_letters_same_coset V' U) _ _ _ _ h
  exact ⟨hq,h.2.1,by rw [← he,ht.2.2]⟩

theorem Regular.turns {u : E → Raw} {x : E} (hu : Regular u x)
    (i : Fin d₀) {t : E → ℝ} (ht : ContDiffAt ℝ 1 t x) :
    Regular (fun z => turn F (u z) i (t z)) x := by
  let w := fun z => turn F (u z) i (t z)
  obtain ⟨Q,hQ,hq⟩ := hu.axis F i
  have ha := axis_move hQ ht
  let K := regularWords w x
  have hl : componentStabilizer (D.axis i) (D.sides i).left ≤ K := by
    intro b hb
    exact (hu b).congr (hq.mono fun z hz =>
      ((turn_sides F (u z) i (t z) _ hz).2.1 ⟨b,hb⟩).symm)
  rcases D.presentation i with h | ⟨U,h⟩
  · apply sep_generate h K hl
    intro b hb
    exact ((ha.mul (hu b)).mul ha.inv).congr (hq.mono fun z hz =>
      ((turn_sides F (u z) i (t z) _ hz).2.2 ⟨b,hb⟩).symm)
  apply hnn_generate h K hl
  exact (ha.mul (hu U.stableLetter)).congr (hq.mono fun z hz =>
    (turn_hnn F (u z) i (t z) _ hz U).2.2.symm)

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
