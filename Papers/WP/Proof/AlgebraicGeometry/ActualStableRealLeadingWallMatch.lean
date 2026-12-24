import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingOrbitLabels

/-! A length-preserving orbit identification supplies the pointwise term in the measured proof. -/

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

open WP.V5.Local.Representation WP.V5.Local.Joint
namespace Cuts
variable {S : Fixed} {L : List ℝ} (J : Cuts S g L)

theorem sum (x : ℝ) (y : S.X) :
    lengthSeries (S := S) g L.length (J.outer x) (J.middle x) (J.inner x) y =
      (∑' e : J.Edge, edge x (J.edgeLabel e) (J.edgeRead y e)) +
      (2 : ℝ≥0∞)⁻¹ * (∑' e : J.Bend, inside x (J.bendRead y e)) := by
  rw [J.outer_sum, Summable.tsum_sum (f := fun e : J.Bend => inside x (J.bendRead y e))
    ENNReal.summable ENNReal.summable, J.inner_sum, mul_add, ← add_assoc]
  rfl

variable {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n} {M : Fin n → ℝ}
    {ρ : BorderedWP.MarkedRepresentation P M}
    {l : SL2Lift (Deck (BorderedWP.markedImage ρ))}
    {hM : ∀ j, 0 < M j} {i : Fin n} (y : S.X) (D : MarkedGaps ρ l hM i)

structure WallMatch where
  outer : J.Edge ≃ D.Edge
  inner : J.Bend ≃ D.Bend
  label : ∀ e, J.edgeLabel e = M (D.destination (outer e))
  waist : ∀ e, J.edgeRead y e = D.waist (outer e)
  pair : ∀ e, J.bendRead y e = D.pair (inner e)

theorem pointwise (a : J.WallMatch y D) :
    lengthSeries (S := S) g L.length (J.outer (M i)) (J.middle (M i))
      (J.inner (M i)) y = ENNReal.ofReal (M i) := by
  rw [J.sum]
  refine Eq.trans ?_ D.mcshane
  congr 1
  · refine Eq.trans ?_ (a.outer.tsum_eq _)
    exact tsum_congr fun e => by rw [a.label, a.waist]; rfl
  congr 1
  refine Eq.trans ?_ (a.inner.tsum_eq _)
  exact tsum_congr fun e => by rw [a.pair]; rfl

theorem toLocalCut (x : ℝ) (h : ∀ z,
    lengthSeries (S := S) g L.length (J.outer x) (J.middle x) (J.inner x) z =
      ENNReal.ofReal x) : LocalCut S g x L := by
  refine ⟨_, _, _, ?_, J.B.presented _, ?_, h⟩
  · intro j hj
    have hh := Finset.mem_range.mpr hj
    rw [outer, dite_eq_left hh]
    exact (J.A ⟨j, hh⟩).presented _
  intro k hk I hI
  have hh := Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk)
  have hi := Finset.mem_powerset.mpr hI
  rw [inner, dite_eq_left hh, dite_eq_left hi]
  exact (J.C ⟨k, hh⟩ ⟨I, hi⟩).presented _

end Cuts
end Fixed

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
