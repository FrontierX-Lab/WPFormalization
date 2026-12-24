import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPPlainSmoothSplit

/-! Recover stable curves from their smooth unmarked parts up to the finite gluing choices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale WP.Topology
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ}

open TopologicalSpace Deligne.Split WP.Geometry


theorem splittable_actual (hr : 2 < 2 * g + n) (C : Physical.Object g n) : Splittable C := by
  by_cases h : ∀ x, SmoothAt C.prestable.projection x
  · let _ := Brody.stable_smooth C h
    exact smooth_splittable hr C
  let _ := C.prestable.proper
  let _ := stable_noetherian C
  let _ := stable_reduced C
  let _ := finite_aut C
  let P := stable_fibre C
  obtain ⟨x,hx⟩ := not_forall.mp h
  let _ : Nonempty ↥C.prestable.curve := ⟨x⟩
  let _ := actualFieldScheme_connected_of_groundConstants_surjective C.prestable.projection
    P.constants.surjective
  obtain ⟨m,⟨e⟩⟩ := Brody.enumerate x
  exact ⟨m,_,NodalPieces.presents_split hr C e ⟨x,hx⟩⟩

theorem countable_same_plain (hr : 2 < 2 * g + n) (C : Physical.Object g n) :
    ∃ S : Set (Physical.Object g n), S.Countable ∧
      ∀ D, SamePlain C D → ∃ Z ∈ S, Nonempty (D ⟶ Z) :=
  countable_of_split C (splittable_actual hr)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
