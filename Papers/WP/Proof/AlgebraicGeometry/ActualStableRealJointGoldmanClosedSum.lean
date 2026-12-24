import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedValue

/-! A boundary product makes the sum of local primitive values independent of the splitting. -/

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


theorem boundary_sum {ι H : Type} [Fintype ι] [Group H]
    {U : Set ℍ} {z w : Word → ℝ} (hz : OnRegion f U z) (hw : OnRegion f U w)
    (m : H →* Deck R.val) (hm : ∀ g, m g • U = U)
    (q : ι → H) (hq : (∏ i, Abelianization.of (q i)) = 1) :
    ∑ i, z (m (q i)) = ∑ i, w (m (q i)) := by
  let v (x : H) := z (m x) - w (m x)
  have he (a b : H) : v (a * b) = v a + v b := by
    unfold v
    rw [map_mul]
    linarith only [hz _ _ (hm a) (hm b),hw _ _ (hm a) (hm b)]
  have h₀ : v 1 = 0 := by simpa using (he 1 1).symm
  let d : H →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (v x)
      map_one' := congrArg Multiplicative.ofAdd h₀
      map_mul' := fun a b => congrArg Multiplicative.ofAdd (he a b) }
  have hp := congrArg (Abelianization.lift d) hq
  simp only [map_prod,Abelianization.lift_apply_of,map_one] at hp
  have h := congrArg Multiplicative.toAdd hp
  rw [toAdd_prod] at h
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  exact h

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
