import Papers.WP.Proof.Local.Representation.QuotientArea
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! The exact cap multiplicity, retaining infinitely many overlapping caps.
On each fixed actual quotient a countable Borel family has a Borel count. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Local.ConformalWitness.BadCapAnchor
open WP.V5.Local.Representation

/-- Count every overlapping cap containing the given point. -/
def capMultiplicity (Γ : SurfaceGroup) (Caps : Set (Set (OrbitSurface Γ))) (q : OrbitSurface Γ) : ℝ≥0∞ :=
  ({A∈Caps | q∈A}.encard:ℝ≥0∞)

theorem capMultiplicity_measurable_fixed_surface (Γ : SurfaceGroup)
    (Caps : Set (Set (OrbitSurface Γ))) (hC : Caps.Countable)
    (hMeas : ∀ A∈Caps,MeasurableSet A) : Measurable (capMultiplicity Γ Caps) := by
  classical
  let : Countable Caps := hC.to_subtype
  have he (q : OrbitSurface Γ) : capMultiplicity Γ Caps q =
      ∑' A : Caps,A.val.indicator (fun _=>(1:ℝ≥0∞)) q := by
    let S : Set Caps := {A | q∈A.val}
    let e : S ≃ {A∈Caps | q∈A} :=
      ⟨fun A=>⟨A.val.val,A.val.property,A.property⟩,
        fun A=>⟨⟨A.val,A.property.1⟩,A.property.2⟩,fun _=>rfl,fun _=>rfl⟩
    rw [capMultiplicity,←ENNReal.tsum_set_one]
    calc
      (∑' _ : {A∈Caps | q∈A},(1:ℝ≥0∞)) = ∑' _ : S,(1:ℝ≥0∞) := (e.tsum_eq (fun _=>1)).symm
      _ = ∑' A : Caps,S.indicator (fun _=>(1:ℝ≥0∞)) A := tsum_subtype S (fun _ : Caps => (1:ℝ≥0∞))
      _ = _ := rfl
  rw [funext he]
  exact Measurable.tsum (fun A : Caps=>measurable_const.indicator (hMeas A.val A.property))

end WP.V5.Local.ConformalWitness.BadCapAnchor
