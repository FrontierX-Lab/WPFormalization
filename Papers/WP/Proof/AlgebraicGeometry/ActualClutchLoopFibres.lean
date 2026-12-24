import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopBase
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableModelImageDescent

/-! Every pulled fibre of the glued projection is prestable of the increased genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
open SepTree.Cutting
namespace Pinch

variable (C : StableMarkedCurveFamily (pt K) g (n + 2))
local notation "σ" => C.prestable.marks
local notation "q" => C.prestable.projection
variable (P : Pinch C.prestable.projection (C.prestable.marks 0) (C.prestable.marks 1))
variable {L : Type} [Field L]

def actualBase (M : Type) [Field M] [Algebra K M] :
    Pinch (pullback.snd (q) (Spec.algebraMap K M))
      (fibreMarks C.prestable (Spec.algebraMap K M) 0)
      (fibreMarks C.prestable (Spec.algebraMap K M) 1) :=
  P.baseExtension M (C.prestable.section_eq 0) (C.prestable.section_eq 1)
    (first_projection _ _ _) (second_projection _ _ _)
    (first_projection _ _ _) (second_projection _ _ _)

theorem field_nodal : HasActualNodalFieldFibres P.d := by
  intro M _ y
  let _ : Algebra K M := (Spec.preimage y).hom.toAlgebra
  have hy : Spec.algebraMap K M = y := Spec.map_preimage y
  rw [← hy]
  exact (actualBase C P M).nodal (C.prestable.geometricFibres M _).nodal

theorem geometric (y : pt L ⟶ pt K) [IsAlgClosed L] :
    Nonempty (PrestableFieldFibre (pullback.snd P.d y) (g + 1)) := by
  let _ : Algebra K L := (Spec.preimage y).hom.toAlgebra
  have hy : Spec.algebraMap K L = y := Spec.map_preimage y
  rw [← hy]
  exact ⟨(actualBase C P L).field_fibre (C.prestable.geometricFibres L _)
    (second_projection _ _ _)⟩

theorem all_fibres (y : pt L ⟶ pt K) :
    Nonempty (PrestableFieldFibre (pullback.snd P.d y) (g + 1)) := by
  let _ := C.prestable.proper
  let _ := P.proper
  let f := Spec.algebraMap L (AlgebraicClosure L)
  exact actualPrestableFieldFibre_of_nodal_fieldExtension _ (field_nodal C P) y f
    (geometric C P (f ≫ y)).some

theorem geom_connected : GeometricallyConnected P.d := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro M _ y
  let H := (all_fibres C P y).some
  let _ := actualPrestableFieldFibre_nonempty H
  exact actualFieldScheme_connected_of_groundConstants_surjective _ H.constants.surjective

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
