import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingFibreNormalization

/-! Allow a different choice of twist origins on each individual neck level. -/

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


namespace Adapted

variable {V : LengthView μ r} {w : S.Words} {pr : ℝ × ℝ → E}
local notation "H" => MulAction.stabilizer S.G w
variable (A : Adapted S V w pr)

theorem glue_slice (G : Offsets S) {m : ℕ} {Z : Fin m → Fixed} (B : Parts A.D Z)
    (t : E) (u : Fixed.twists Z r) :
    (G.changed A).sewn (V.put t) B u =
      A.glue (t,G.inverse.onSlice A (V.put t) (B.parameters u)) := by
  apply ((G.changed A).eq_sewn _ _).mpr
  change G.change A (A.read (A.glue _)) = _
  rw [A.read_glue,G.change_eq,G.inverse_slice]

end Adapted

def PointwiseSewing (S : Fixed) (V : LengthView μ r) (Y : E → Description)
    (w : S.Words) (pr : ℝ × ℝ → E) : Prop :=
  ∃ A : Adapted S V w pr, ∀ x, ∃ (G : Offsets S) (m : ℕ) (Z : Fin m → Fixed)
    (B : Parts A.D Z), Y (V.read x) = labelsOf Z x ∧ Nonempty ((G.changed A).Sewing x B)

theorem PointwiseSewing.placement [SFinite μ] {V : LengthView μ r} {w : S.Words}
    {pr : ℝ × ℝ → E} {Y : E → Description}
    (h : PointwiseSewing S V Y w pr) : Nonempty (Placement S μ Y w pr) := by
  obtain ⟨A,hA⟩ := h
  let _ := rawSigma A.D
  refine ⟨⟨Raw A.D,rawMeasure A.D,A.glue,A.glue_preserving,?_,?_⟩⟩
  · filter_upwards [A.right] with t ht
    exact Eventually.of_forall ht
  filter_upwards [V.read_put] with t ht
  obtain ⟨G,m,Z,B,hZ,⟨K⟩⟩ := hA (V.put t)
  rw [ht] at hZ
  refine ⟨m,r,Z,V.put t,hZ,_,(G.inverse.slice_preserving A (V.put t)).comp
    B.parameters_preserving,?_⟩
  have he := funext (A.glue_slice G B t)
  exact ⟨he ▸ K.cutting⟩

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
