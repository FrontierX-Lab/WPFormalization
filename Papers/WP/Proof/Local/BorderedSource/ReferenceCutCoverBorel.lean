import Papers.WP.Proof.Local.BorderedSource.ReferenceCutCover
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! The fixed-curve cover carries the actual quotient Borel structure.
Both the original moduli point and the physical length are readable
there before equipping the cover with its ordinary WP measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.FN (PeripheralSystem Representation physicalLength)

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} (b : Deck R.val)

instance referenceCutCoverTopology : TopologicalSpace (ReferenceCutCover P L b) :=
  inferInstanceAs (TopologicalSpace (Quot (referenceCutRelation (P:=P) (L:=L) b)))

instance referenceCutCoverMeasurableSpace : MeasurableSpace (ReferenceCutCover P L b) :=
  borel (ReferenceCutCover P L b)

instance referenceCutCoverBorelSpace : BorelSpace (ReferenceCutCover P L b) := ⟨rfl⟩

/-- Forgetting the designated reference geodesic is continuous for the
actual quotient topologies. -/
theorem referenceCutForget_continuous :
    Continuous (referenceCutForget (P:=P) (L:=L) b) :=
  continuous_quot_lift _ continuous_quot_mk

/-- The half-line length tests on the exact stabilizer cover are Borel.
The open sublevels are the union of open displacement tests. -/
theorem referenceCutLength_measurable :
    Measurable (referenceCutLength (P:=P) (L:=L) b) := by
  apply measurable_of_Iio
  intro t
  apply IsOpen.measurableSet
  let q := referenceCutPoint (P:=P) (L:=L) b
  have hq : IsQuotientMap q := isQuotientMap_quot_mk
  apply hq.1.isOpen_preimage.mp
  have hEq : q ⁻¹' (referenceCutLength b ⁻¹' Iio t) =
      ⋃ z : ℍ, {ρ : BorderedWP.MarkedRepresentation P L | dist z (ρ.val.hom b • z) < t} := by
    ext ρ
    change physicalLength (ρ.val.hom b) < t ↔ _
    have hBelow : BddBelow (range (fun z : ℍ => dist z (ρ.val.hom b • z))) :=
      ⟨0,fun _ ⟨_,hz⟩ => hz ▸ dist_nonneg⟩
    rw [physicalLength,csInf_lt_iff hBelow ⟨_,mem_range_self UpperHalfPlane.I⟩]
    constructor
    · rintro ⟨_,⟨z,rfl⟩,hz⟩
      exact mem_iUnion.mpr ⟨z,hz⟩
    · intro h
      obtain ⟨z,hz⟩ := mem_iUnion.mp h
      exact ⟨_,mem_range_self z,hz⟩
  rw [hEq]
  apply isOpen_iUnion
  intro z
  have hEval : Continuous (fun ρ : Representation R => ρ.hom b) :=
    (continuous_apply b).comp continuous_induced_dom
  exact isOpen_lt (continuous_const.dist ((hEval.comp continuous_subtype_val).smul continuous_const))
    continuous_const

end WP.V5.Local.BorderedSource
