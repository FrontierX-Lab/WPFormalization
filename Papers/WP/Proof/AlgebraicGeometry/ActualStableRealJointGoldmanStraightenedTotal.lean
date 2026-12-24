import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedValue
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanOrientedShores
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedPhysical

/-! Straightening a marked waist preserves the closed cup total. -/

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
variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
open WP.V5.Local.MarkedReference
local notation "Word" => Deck R.val
variable (f : Deck R.val → Deck R.val → ℝ)
  (hf : ∀ a b c, barBoundary f a b c = 0)


variable {g : ℕ} {D : ReferencePants R P g} {j : Fin (WP.dimension g n)}

theorem carry_region {Z : Set ℍ → Word → ℝ} {U : Set ℍ} (J : Set ℍ → Set ℍ) (e : MulAut Word)
    (he : ∀ a : Word, J (a • U) = e a • J U) (h : Regional f (J U) Z) :
    Regional (fun a b => f (e a) (e b)) U (fun S t => Z (J S) (e t)) := by
  have hm (a : Word) (ha : a • U = U) : e a • J U = J U := by rw [← he,ha]
  constructor
  · intro a b ha hb
    dsimp only
    rw [map_mul]
    exact h.1 _ _ (hm _ ha) (hm _ hb)
  intro t a ha
  dsimp only [shiftTerm]
  rw [he,map_mul,map_mul,map_inv]
  exact h.2 (e t) (e a) (hm _ ha)

set_option maxHeartbeats 1150000 in
-- Pull both stabilizer primitives through the same equivariant map of actual chambers.
include hf in
theorem straightened_total {E : ReferencePants R P g} {k : Fin (WP.dimension g n)}
    (A : Cut D j) (hA : ends A = []) (B : Cut E k) (hB : ends B = [])
    (e : MulAut (Deck R.val)) (he : GeometricMarkingChange P e)
    (ht : (E.axis k).deck = e (D.axis j).deck) :
    total (fun a b => f (e a) (e b)) A = total f B := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨Z,hZ⟩ := axis_family f hf (E.axis k) (E.simple k) l P
  have hp := physical_primitive f (E.axis k) l Z hZ
  obtain ⟨T,hT,hE⟩ := he.2
  obtain ⟨I,hI,hL,hR⟩ := straightened_shores (D.axis j) (E.axis k) (D.sides j) (E.sides k)
    (D.simple j) (E.simple k) e ht R.property.2 T hT hE
  let p := fun _ : Fin 1 => D.axis j
  let q := fun _ : Fin 1 => E.axis k
  let J := Function.extend (CutTree.componentRegion R.val p)
    (fun c => CutTree.componentRegion R.val q (I c)) (fun _ => ∅)
  have hJ (c : CutTree.Vertex R.val p) :
      J (CutTree.componentRegion R.val p c) = CutTree.componentRegion R.val q (I c) :=
    (CutTree.componentRegion_injective R.val p).extend_apply _ _ _
  have hM (c : CutComponent (D.axis j)) (d : Word) :
      J (d • componentRegion (D.axis j) c) = e d • J (componentRegion (D.axis j) c) := by
    change J ((fun z : ℍ => (d : PSL2) • z) '' componentRegion (D.axis j) c) = _
    rw [← actualSingleCutComponentEquiv_region R.val (D.axis j) c]
    unfold p at hJ
    rw [← CutTree.componentRegion_move,hJ,hI,hJ]
    exact CutTree.componentRegion_move _ _ _ _
  have hJ₁ : J (componentRegion (D.axis j) (D.sides j).left) =
      componentRegion (E.axis k) (E.sides k).left := by
    unfold p q at hJ
    rw [← actualSingleCutComponentEquiv_region R.val (D.axis j) _,hJ,hL,
      actualSingleCutComponentEquiv_region]
  have hJ₂ : J (componentRegion (D.axis j) (D.sides j).right) =
      componentRegion (E.axis k) (E.sides k).right := by
    unfold p q at hJ
    rw [← actualSingleCutComponentEquiv_region R.val (D.axis j) _,hJ,hR,
      actualSingleCutComponentEquiv_region]
  rw [closed_value _ A hA
    (carry_region f J e (hM _) (hJ₁.symm ▸ hp (E.sides k).left))
    (carry_region f J e (hM _) (hJ₂.symm ▸ hp (E.sides k).right)),
    closed_value f B hB (hp _) (hp _)]
  rw [hJ₁,hJ₂,ht]

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
