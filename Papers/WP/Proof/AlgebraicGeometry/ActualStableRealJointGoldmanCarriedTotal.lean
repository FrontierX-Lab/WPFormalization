import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedValue
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCarriedShores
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
variable {T : CofiniteSurfaceGroup} (f : Deck T.val → Deck T.val → ℝ)


variable {g : ℕ} {D : ReferencePants R P g} {j : Fin (WP.dimension g n)}

theorem carry_cross {Z : Set ℍ → Deck T.val → ℝ} {U : Set ℍ} (J : Set ℍ → Set ℍ) (e : Word ≃*
  Deck T.val)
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
theorem carried_total
    (A : Cut D j) (hA : ends A = []) (b : PSLAxis T.val) (S : CutSides b)
    (hb : InjOn (fun t => WP.V5.Local.Representation.projection T.val (b.axis t)) (Ico 0 b.period))
    (e : Deck R.val ≃* Deck T.val) (ht : b.deck = e (D.axis j).deck)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hE : ∀ (g : Deck R.val) (z : ℍ), F ((g : PSL2) • z) = (e g : PSL2) • F z)
    (Z : Set ℍ → Deck T.val → ℝ) (hp : ∀ C, Regional f (componentRegion b C) Z) :
    total (fun a b => f (e a) (e b)) A =
      Z (componentRegion b S.right) b.deck - Z (componentRegion b S.left) b.deck := by
  obtain ⟨I,hI,hL,hR⟩ := carried_shores (D.axis j) b (D.sides j) S
    (D.simple j) hb e ht R.property.2 F hF hE
  let p := fun _ : Fin 1 => D.axis j
  let q := fun _ : Fin 1 => b
  let J := Function.extend (CutTree.componentRegion R.val p)
    (fun c => CutTree.componentRegion T.val q (I c)) (fun _ => ∅)
  have hJ (c : CutTree.Vertex R.val p) :
      J (CutTree.componentRegion R.val p c) = CutTree.componentRegion T.val q (I c) :=
    (CutTree.componentRegion_injective R.val p).extend_apply _ _ _
  have hM (c : CutComponent (D.axis j)) (d : Word) :
      J (d • componentRegion (D.axis j) c) = e d • J (componentRegion (D.axis j) c) := by
    change J ((fun z : ℍ => (d : PSL2) • z) '' componentRegion (D.axis j) c) = _
    rw [← actualSingleCutComponentEquiv_region R.val (D.axis j) c]
    unfold p at hJ
    rw [← CutTree.componentRegion_move,hJ,hI,hJ]
    exact CutTree.componentRegion_move _ _ _ _
  have hJ₁ : J (componentRegion (D.axis j) (D.sides j).left) =
      componentRegion b S.left := by
    unfold p q at hJ
    rw [← actualSingleCutComponentEquiv_region R.val (D.axis j) _,hJ,hL,
      actualSingleCutComponentEquiv_region]
  have hJ₂ : J (componentRegion (D.axis j) (D.sides j).right) =
      componentRegion b S.right := by
    unfold p q at hJ
    rw [← actualSingleCutComponentEquiv_region R.val (D.axis j) _,hJ,hR,
      actualSingleCutComponentEquiv_region]
  rw [closed_value _ A hA
    (carry_cross f J e (hM _) (hJ₁.symm ▸ hp S.left))
    (carry_cross f J e (hM _) (hJ₂.symm ▸ hp S.right))]
  rw [hJ₁,hJ₂,ht]

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
