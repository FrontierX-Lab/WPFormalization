import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingSewnAction

/-! The physical sewing data imply the measured placement including every fibre. -/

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


variable {m : ℕ} {Z : Fin m → Fixed} {D : MulticurveCutData n r}

variable {V : LengthView μ r} {w : S.Words} {pr : ℝ × ℝ → E}

def Geometric (S : Fixed) (V : LengthView μ r) (Y : E → Description) (w : S.Words)
    (pr : ℝ × ℝ → E) : Prop :=
  ∃ A : Adapted S V w pr, ∀ x : PositiveLengths r, ∃ (m : ℕ) (Z : Fin m → Fixed) (B : Parts A.D Z),
    Y (V.read x) = labelsOf Z x ∧ Nonempty (A.Sewing x B)

theorem Geometric.placement [SFinite μ] {Y : E → Description} (h : Geometric S V Y w pr) :
    Nonempty (Placement S μ Y w pr) := by
  obtain ⟨A,hA⟩ := h
  let _ := rawSigma A.D
  refine ⟨⟨Raw A.D,rawMeasure A.D,A.glue,A.glue_preserving,?_,?_⟩⟩
  · filter_upwards [A.right] with t ht
    exact Eventually.of_forall ht
  filter_upwards [V.read_put] with t ht
  obtain ⟨m,Z,B,hZ,⟨K⟩⟩ := hA (V.put t)
  rw [ht] at hZ
  exact ⟨m,r,Z,V.put t,hZ,B.parameters,B.parameters_preserving,⟨K.cutting⟩⟩

theorem Geometric.cut [SFinite μ] {Y : E → Description}
    (h : Geometric S V Y w pr) (hp : Measurable pr)
    (ha : Actual (S := S) (MulAction.stabilizer S.G w)) :
    ∃ U : Cut S μ Y, U.H = MulAction.stabilizer S.G w ∧ ∀ y,
      U.read y = pr (readWords (S := S) y w) := by
  obtain ⟨A⟩ := h.placement
  exact ⟨A.cut hp ha,rfl,fun _ => rfl⟩

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
