import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingFrozen

/-! The chart normalization preserves each individual physical fibre measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements

open scoped UpperHalfPlane
variable {S : Fixed}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {r : ℕ}



namespace Offsets

variable {V : LengthView μ r} {w : S.Words} {pr : ℝ × ℝ → E} (G : Offsets S)
variable (A : Adapted S V w pr)
local notation "J" => cutFNPositiveCoordinates A.D A.slot
local notation "X" => PositiveLengths r × Raw A.D

theorem frozen_eq (x y : PositiveLengths r) (u : Raw A.D) :
    (G.frozen A x).change A (y,u) = (y,G.onSlice A x u) := by
  have hl : (fun i => Sum.elim x.val (fun _ => ((J).symm (y,u)).val.1 i) (A.slot i)) =
      ((J).symm (x,u)).val.1 := by
    funext i
    let L (j : CutFNChildSlot A.D) := (u.2 j.1).val.1 j.2
    change Sum.elim x.val (fun _ => Sum.elim y.val L (A.slot i)) (A.slot i) =
      Sum.elim x.val L (A.slot i)
    cases A.slot i <;> rfl
  have ht : ((G.frozen A x).apply ((J).symm (y,u))).val.2 =
      (G.apply ((J).symm (x,u))).val.2 := by
    simp only [apply,frozen,hl]
    rfl
  rw [change_eq]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun c => ?_))
  · exact congrFun ht (A.index i)
  refine Subtype.ext (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · simp [onSlice,change,cutFNPositiveCoordinates,apply]
  exact congrFun ht (A.slot.symm (.inr ⟨c,j⟩))

theorem change_preserving :
    MeasurePreserving (G.change A) (positiveLengthMeasure.prod (rawMeasure A.D))
      (positiveLengthMeasure.prod (rawMeasure A.D)) := by
  have he : G.change A = (G.changed A).chart ∘ A.chart.symm := by
    funext v
    have h (B : Adapted S V w pr) (y : S.X) : B.chart y = B.read y :=
      congrFun B.chart_exists.choose_spec.1 y
    rw [comp_apply,h]
    change _ = G.change A (A.read (A.chart.symm v))
    rw [← h,A.chart.apply_symm_apply]
  rw [he]
  exact (G.changed A).chart_exists.choose_spec.2.comp A.chart_exists.choose_spec.2.symm

theorem slice_preserving (x : PositiveLengths r) :
    MeasurePreserving (G.onSlice A x) (rawMeasure A.D) (rawMeasure A.D) := by
  let _ := rawSigma A.D
  have h : (G.frozen A x).change A = fun v : X => (v.1,G.onSlice A x v.2) :=
    funext fun v => G.frozen_eq A x v.1 v.2
  apply cancel_lengths (r := r)
  rw [← h]
  exact (G.frozen A x).change_preserving A

end Offsets

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
