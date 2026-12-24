import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreDisjoint

/-! The two adjacent chambers label distinct sides in either order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise
namespace Shore



theorem both_sides {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
    (a : PSLAxis R.val) (S : CutSides a) (U V : Set ℍ) (i j : ℕ)
    (hd : ∀ d : Deck R.val, d • U ≠ V) (hn : i - 1 + (j - 1) = n)
    (hU : ∃ C : CutComponent a, (C = S.left ∨ C = S.right) ∧
      (∃ d : Deck R.val, componentRegion a C = d • U) ∧ Nonempty (SingleChamber P a C i))
    (hV : ∃ C : CutComponent a, (C = S.left ∨ C = S.right) ∧
      (∃ d : Deck R.val, componentRegion a C = d • V) ∧ Nonempty (SingleChamber P a C j)) :
    IsSeparatingCut S ∧ ∃ l r : ℕ, (l - 1) + (r - 1) = n ∧
      Nonempty (SingleChamber P a S.left l) ∧ Nonempty (SingleChamber P a S.right r) := by
  obtain ⟨C,hC,⟨u,hu⟩,hc⟩ := hU
  obtain ⟨D,hD,⟨v,hv⟩,he⟩ := hV
  have hneq (b : Deck R.val) : b • componentRegion a C ≠ componentRegion a D := by
    intro h
    apply hd (v⁻¹ * b * u)
    rw [mul_smul,mul_smul,← hu,h,hv,inv_smul_smul]
  have hne : C ≠ D := by
    intro h
    exact hneq 1 (by rw [one_smul,h])
  rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨hneq,i,j,hn,hc,he⟩
  · refine ⟨?_,j,i,(Nat.add_comm _ _).trans hn,he,hc⟩
    intro b hb
    apply hneq b⁻¹
    change b • componentRegion a S.left = componentRegion a S.right at hb
    rw [← hb,inv_smul_smul]
  · exact (hne rfl).elim

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
