import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFilledChamberCuspPair
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FilledCuspLocalSwap
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeRelabelling
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCommonCuffTraceMeasure
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus

/-! Swapping two original cusps in the same actual pair of pants
preserves all physical reference cuffs and their original marked measure. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Function Filter Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)

variable {R : CofiniteSurfaceGroup} {g n : ℕ} (P : PeripheralSystem R.val n)
variable (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
variable (D : ReferencePants R P g)

local notation "Δ" => l.group
local notation "π" => OrbitSurface.projection Δ
local notation "F" => orderedCut Δ (actualReferencePantsCut R l P D).classes
local notation "β" => peripheralCuspClassEquiv R.val l P

/-- A transposition with both original cusp slots in one actual
pants vertex admits a based lift fixing every true cuff downstairs. -/
theorem original_same_chamber_cusp_swap_fixes_reference_cuffs
    (i j : Fin n) (hij : i ≠ j) (k : Fin (pantsDimension g n))
    (hSame : cuspVertex Δ F (β i) = cuspVertex Δ F (β j)) :
    ∃ r : PeripheralRelabelling P (Equiv.swap i j),
      ∀ a, (projection R.val ∘ r.lift) '' axisWall (D.axis a) = curveTrace (D.axis a) := by
  classical
  let C := actualReferencePantsCut R l P D
  have hNativeTrace (a : Fin (pantsDimension g n)) :
      Classes.trace Δ (C.classes a) = π '' axisWall (D.axis a) := by
    rw [C.class_eq a,Classes.trace_classOf]
    rfl
  obtain ⟨U,hU,hUConn,hNew,hOld⟩ := actual_filled_cut_component_two_cusps Δ F (β i) (β j) hSame
  have hMarks (a : Fin n) : newPoint Δ (β a) ∈ U ↔ a = i ∨ a = j := by
    rw [hNew]
    exact or_congr ((peripheralCuspClassEquiv R.val l P).injective.eq_iff)
      ((peripheralCuspClassEquiv R.val l P).injective.eq_iff)
  obtain ⟨H,h,K,hK,hKU,hFix,hH,hC⟩ :=
    exists_filled_homeomorph_swapping_centers_in_region Δ β i j hij U hU hUConn hMarks
  have hOutside (a : Fin (pantsDimension g n)) {z : ℍ} (hz : z ∈ axisWall (D.axis a)) :
      oldPoint Δ (π z) ∉ K := by
    intro hp
    have hP : π z ∈ complement Δ F := hOld (hKU hp)
    apply hP
    have ha : C.classes a ∈ F := Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩
    exact ⟨C.classes a,ha,hNativeTrace a ▸ mem_image_of_mem π hz⟩
  let z₀ := (D.axis k).axis 0
  have hNear : ∀ᶠ p in nhds (π z₀), h p = p := by
    have hOpen := (hK.isClosed.isOpen_compl.preimage (continuous_oldPoint Δ)).mem_nhds
      (hOutside k (mem_range_self 0))
    filter_upwards [hOpen] with p hp
    exact Sum.inl_injective ((hH p).symm.trans (hFix hp))
  obtain ⟨r,hr⟩ := peripheralRelabelling_of_filled_homeomorph P l (Equiv.swap i j)
    H h z₀ hNear hH hC
  refine ⟨r,fun a => ?_⟩
  apply image_congr
  intro z hz
  have hFixed : h (π z) = π z := Sum.inl_injective
    ((hH (π z)).symm.trans (hFix (hOutside a hz)))
  change projection R.val (r.lift z) = projection R.val z
  exact congrArg (liftHomeomorph R.val l) ((hr z).trans hFixed)

/-- The original same-pants cusp transposition preserves every mixed
fixed-length marked FN measure on this actual cut. -/
theorem original_same_chamber_cusp_swap_marked_measure
    (i j : Fin n) (hij : i ≠ j) (k : Fin (pantsDimension g n))
    (hSame : cuspVertex Δ F (β i) = cuspVertex Δ F (β j))
    (L : Fin n → ℝ) (C₀ : BorderedWP.ClassicalFNCoordinates D L)
    (C₁ : BorderedWP.ClassicalFNCoordinates D (L ∘ Equiv.swap i j)) :
    ∃ r : PeripheralRelabelling P (Equiv.swap i j),
      MeasurePreserving (r.markedHomeomorph P L)
        (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) := by
  obtain ⟨r,hr⟩ := original_same_chamber_cusp_swap_fixes_reference_cuffs P l D i j hij k hSame
  exact ⟨r,original_bordered_markedFNMeasure_preserved_of_common_cuff_traces
    l C₀ C₁ r (Equiv.refl _) hr⟩

#print axioms original_same_chamber_cusp_swap_fixes_reference_cuffs
#print axioms original_same_chamber_cusp_swap_marked_measure

end WP.V5.BoundaryRelabelProposal
