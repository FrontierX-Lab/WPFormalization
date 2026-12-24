import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedValue

/-! Sum a real contribution along the chambers and then along the two ends of each cuff. -/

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
variable {R : CofiniteSurfaceGroup}
local notation "Word" => Deck R.val
variable (f : Deck R.val → Deck R.val → ℝ)
  (hf : ∀ a b c, barBoundary f a b c = 0)


theorem halfwall_sum {r : ℕ} {ι : Type} [Finite ι] [DecidableEq ι]
    (d : Fin r × Fin 2 → ι) (z w : ι → Fin r × Fin 2 → ℝ)
    (v : Fin r × Fin 2 → ℝ) (c : Fin r → ℝ)
    (h : ∀ i, (∑ s : {s // d s = i}, z i s.val) = ∑ s : {s // d s = i}, w i s.val) :
    (∑ i, (z (d (i, 0)) (i, 0) + v (i, 0) + (z (d (i, 1)) (i, 1) + v (i, 1)) - c i)) =
    (∑ i, (w (d (i, 0)) (i, 0) + v (i, 0) + (w (d (i, 1)) (i, 1) + v (i, 1)) - c i)) := by
  let _ := Fintype.ofFinite ι
  let zz (s : Fin r × Fin 2) := z (d s) s + v s
  let ww (s : Fin r × Fin 2) := w (d s) s + v s
  have he : ∑ s, zz s = ∑ s, ww s := by
    let e := Equiv.sigmaFiberEquiv d
    rw [← e.sum_comp zz,← e.sum_comp ww,Fintype.sum_sigma,Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz (s : {s // d s = i}) : zz s.val = z i s.val + v s.val := by
      unfold zz
      rw [s.property]
    have hw (s : {s // d s = i}) : ww s.val = w i s.val + v s.val := by
      unfold ww
      rw [s.property]
    change (∑ s : {s // d s = i}, zz s.val) = ∑ s : {s // d s = i}, ww s.val
    simp only [hz,hw,Finset.sum_add_distrib,h i]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [Fin.sum_univ_two] at he
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  exact congrArg (fun x => x - ∑ i, c i) he

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
