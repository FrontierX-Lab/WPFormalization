import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedValue

/-! Transport a regional primitive through an equivariant change of marking. -/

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


variable {U : Set ℍ} {Z : Set ℍ → Deck R.val → ℝ}
  (e : MulAut (Deck R.val)) (T : ℍ ≃ₜ ℍ)
  (hT : ∀ a : Deck R.val, ∀ z, T ((a : PSL2) • z) = (e a : PSL2) • T z)

include hT in
theorem move_region (h : Regional f (T '' U) Z) :
    Regional (fun a b => f (e a) (e b)) U (fun S t => Z (T '' S) (e t)) := by
  have hi (d : Deck R.val) : T '' (d • U) = e d • (T '' U) := by
    change T '' ((fun z => (d : PSL2) • z) '' U) = (fun z => (e d : PSL2) • z) '' (T '' U)
    rw [image_image,image_image]
    exact image_congr fun z _ => hT d z
  have hm (a : Word) (ha : a • U = U) : e a • (T '' U) = T '' U := by rw [← hi,ha]
  constructor
  · intro a b ha hb
    dsimp only
    rw [map_mul]
    exact h.1 _ _ (hm _ ha) (hm _ hb)
  intro t a ha
  dsimp only [shiftTerm]
  rw [hi,map_mul,map_mul,map_inv]
  exact h.2 (e t) (e a) (hm _ ha)

include hf in
theorem inner_total {g n : ℕ} {P : PeripheralSystem R.val n} {D : ReferencePants R P g}
    {j : Fin (WP.dimension g n)} (A : Cut D j) (hA : ends A = []) (d : Word) :
    total (fun a b => f (e a) (e b)) A =
      total (fun a b => f ((MulAut.conj d * e) a) ((MulAut.conj d * e) b)) A := by
  let q (a : Word) := shiftTerm f d (e a)
  let r (a b : Word) := f ((MulAut.conj d * e) a) ((MulAut.conj d * e) b)
  have he : (fun a b => f (e a) (e b)) = (fun a b => r a b + diff q a b) := by
    funext a b
    change f (e a) (e b) = f (d * e a * d⁻¹) (d * e b * d⁻¹) +
      (shiftTerm f d (e b) - shiftTerm f d (e (a * b)) + shiftTerm f d (e a))
    rw [map_mul]
    linarith only [shift_pair f hf d (e a) (e b)]
  rw [he,total_add,total_diff,hA,List.map_nil,List.sum_nil,add_zero]

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
