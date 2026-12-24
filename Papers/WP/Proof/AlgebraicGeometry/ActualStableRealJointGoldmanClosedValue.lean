import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedRegion

/-! A closed Goldman total is the jump of the adjacent stabilizer primitives. -/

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


theorem OnRegion.polygon {U : Set ℍ} {z : Word → ℝ} (h : OnRegion f U z)
    {p q : List (Deck R.val)} (A : Goldman.Polygon (MulAction.stabilizer (Deck R.val) U) p q) :
    evaluate A.chain f = (A.ends.map z).sum + (p.map z).sum - (q.map z).sum := by
  rw [← A.boundary]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  exact congrArg (y.1 * ·) (h _ _ (A.supported y hy).1 (A.supported y hy).2)

variable {g n : ℕ} {P : PeripheralSystem R.val n} {D : ReferencePants R P g}
  {j : Fin (WP.dimension g n)} {Z : Set ℍ → Deck R.val → ℝ}
set_option quotPrecheck false
local notation "L₀" => componentRegion (D.axis j) (D.sides j).left
local notation "R₀" => componentRegion (D.axis j) (D.sides j).right

theorem closed_value (A : Cut D j) (hA : ends A = [])
    (hL : Regional f (L₀) Z) (hR : Regional f (R₀) Z) :
    total f A = Z (R₀) (D.axis j).deck - Z (L₀) (D.axis j).deck := by
  rcases A with A|A
  · obtain ⟨h,h'⟩ := List.append_eq_nil_iff.mp hA
    rw [total,OnRegion.polygon f hL.1 A.left,OnRegion.polygon f hR.1 A.right,h,h']
    simp [sub_eq_add_neg,add_comm]
  let t := A.seam.stableLetter
  let a := (D.axis j).deck
  have hs : t • (L₀) = R₀ := A.seam.sideImage
  have he : (t⁻¹ * a * t) • (L₀) = L₀ :=
    A.seam.conjugateEdgeLeft (seamWord (D.sides j))
  have h := hL.2 t _ he
  rw [hs,shiftTerm,show t * (t⁻¹ * a * t) * t⁻¹ = a by group] at h
  change A.body.ends = [] at hA
  rw [total,OnRegion.polygon f hL.1 A.body,hA]
  simp only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,zero_add,add_zero,strip,
    returnEdge]
  change Z (L₀) (t⁻¹ * a * t) - Z (L₀) a + (f a t - f t (t⁻¹ * a * t)) = _
  rw [← h]
  ring

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
