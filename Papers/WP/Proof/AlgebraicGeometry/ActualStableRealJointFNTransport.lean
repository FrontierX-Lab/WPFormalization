import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNSelection

/-! The actual change-of-marking torsor, including any ineffective stabilizer. -/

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

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)


variable (a : ℕ) (π : RealModel (WP.dimension g n) → BorderedWP.Moduli P L)
  (α : RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2)

local notation "H" => BorderedWP.actualStabilizer P L C (O.centre a)
local notation "B" => Branch (region F O a) (quotient F) π

open BorderedWP

abbrev Transport (C : BorderedWP.InversePrecompositionAction P L M)
    (y x : BorderedWP.MarkedClass P L) :=
  {t : WPSource.MappingClass P M // move P L C t y = x}

theorem transport_iff (C : BorderedWP.InversePrecompositionAction P L M)
    (y x : BorderedWP.MarkedClass P L) :
    Nonempty (Transport C y x) ↔ forgetMarking P L y = forgetMarking P L x := by
  rw [C.orbit_fibres]
  exact nonempty_subtype

def transportEquiv {y x : BorderedWP.MarkedClass P L} (b : Transport C y x) :
    Transport C y x ≃ BorderedWP.actualStabilizer P L C x := by
  let _ := C.action
  have hb : b.val • y = x := b.property
  refine
    { toFun := fun t => ⟨t.val * b.val⁻¹, ?_⟩
      invFun := fun a => ⟨a.val * b.val, ?_⟩
      left_inv := fun t => Subtype.ext (inv_mul_cancel_right _ _)
      right_inv := fun t => Subtype.ext (mul_inv_cancel_right _ _) }
  · change (t.val * b.val⁻¹) • x = x
    rw [mul_smul, inv_smul_eq_iff.mpr hb.symm]
    exact t.property
  · change (a.val * b.val) • y = x
    rw [mul_smul,hb]
    exact a.property

theorem transport_mem {x y : BorderedWP.MarkedClass P L} (hx : x ∈ O.domain a)
    (hy : y ∈ O.domain a) (t : Transport C y x) : t.val ∈ H := by
  by_contra hn
  exact disjoint_left.mp (O.separated a _ hn) ⟨y,hy,t.property⟩ hx

namespace Refinement

variable {F O a π α} {K : Set (RealModel (WP.dimension g n))}
    (R : Refinement F O a π α K)

theorem marking_projection (y : K) : forgetMarking P L (R.marking y) = π y.val := by
  have ht := R.selected y
  rw [← R.cell_target (1 : H)] at ht
  obtain ⟨z,hz,h⟩ := ht
  have he := ((R.cell_identify 1 y z _).mp ⟨hz,h⟩).2
  let _ := C.action
  change coords F ((1 : WPSource.MappingClass P M) • R.marking y) = z at he
  rw [one_smul] at he
  rw [← quotient_coords F,he,← (R.cell 1 _).projects z hz,h]

end Refinement

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
