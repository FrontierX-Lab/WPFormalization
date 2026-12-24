import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnRead
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistCircle

/-! Invariant connections on the finite-dimensional length and twist chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory Set
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery

open ComplexEtale Boundary
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint

variable {d : ℕ}
local notation "V" => RealModel d


open WP.V5.GenuineChildCut WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
variable {g n : ℕ} {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D E : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D 0)
local notation "d₀" => WP.dimension g n
local notation "R₀" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P 0
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "I₀" => Fin d₀


theorem turn_in_chart (i : I₀) (s : ℝ) (x : X₀) :
    coords F (waistTurn F i s x) = linearTurn (generatorAt i) s (coords F x) := by
  have hc : coords F x (ordered d₀ (.inl i)) = cuff D i x := coords_cuff F _ _
  rw [waistTurn_coords, generatorAt_add, hc]

theorem turn_in_range (i : I₀) (x : R₀) (hx : x ∈ Set.range (coords F)) (t : ℝ) :
    linearTurn (generatorAt i) t x ∈ Set.range (coords F) := by
  obtain ⟨y,rfl⟩ := hx
  exact ⟨_,turn_in_chart F i t y⟩

theorem chart_open : IsOpen (Set.range (coords F)) := by
  have he : Set.range (coords F) = (split g n) ⁻¹' fnPositiveCone g n := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      rw [mem_preimage,coords,MeasurableEquiv.apply_symm_apply]
      exact (F.chart x).property
    · intro hy
      refine ⟨F.chart.symm ⟨_,hy⟩,?_⟩
      simp [coords]
  have hd : Continuous (split g n) := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
    · exact continuous_apply (ordered d₀ (.inl i))
    · exact continuous_apply (ordered d₀ (.inr i))
  rw [he]
  exact (fnPositiveCone_open g n).preimage hd

theorem deck_turn (i : I₀) :
    ∃ b : MappingClass P (actualGeometricMarkingGroup P), ∀ x : X₀,
      coords F (move P 0 (actualBorderedInversePrecompositionAction P 0 _) b x) =
        linearTurn (generatorAt i) 1 (coords F x) := by
  obtain ⟨b,hb⟩ := waistTurn_integer F i 1
  exact ⟨b, fun x => by rw [← hb, turn_in_chart,Int.cast_one]⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
