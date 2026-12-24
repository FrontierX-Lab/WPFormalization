import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockContinuous

/-! Measurable twist origins on a saturated fixed-length slice. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair

open WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier WP.V5.Local.Statements
namespace Trinion.Stock

open MeasureTheory
variable {g n : ℕ}
local notation "X" => PositiveFNDomain g n
local notation "J" => Fin (pantsDimension g n)

theorem zero_section (s : Set X) (hs : MeasurableSet s)
    (sat : ∀ p ∈ s, ∀ q : X, p.val.1 = q.val.1 → q ∈ s)
    (u : s → ℝ) (hu : Measurable u)
    (hinv : ∀ (p : X) (hp : p ∈ s) (i : J) (t : ℝ),
      u ⟨borderedFNTwistCoordinate i p t,sat p hp _ rfl⟩ = u ⟨p,hp⟩) :
    ∃ b : (J → ℝ) → ℝ, Measurable b ∧ ∀ p : s, b p.val.val.1 = u p := by
  classical
  have hCone : MeasurableSet (fnPositiveCone g n) := by
    unfold fnPositiveCone
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
      ((measurable_pi_apply i).comp measurable_fst)
  obtain ⟨f,hf,hef⟩ :=
    (MeasurableEmbedding.subtype_coe hs).exists_measurable_extend hu (fun _ => ⟨0⟩)
  obtain ⟨a,ha,hea⟩ :=
    (MeasurableEmbedding.subtype_coe hCone).exists_measurable_extend hf (fun _ => ⟨0⟩)
  refine ⟨fun l => a (l,0),ha.comp (measurable_id.prodMk measurable_const),?_⟩
  intro p
  let q (I : Finset J) : X :=
    ⟨(p.val.val.1,fun i => if i ∈ I then 0 else p.val.val.2 i),p.val.property⟩
  have hq (I : Finset J) : q I ∈ s := sat _ p.property _ rfl
  have h (I : Finset J) : u ⟨q I,hq I⟩ = u p := by
    induction I using Finset.induction_on with
    | empty => simp [q]
    | @insert i I hi h =>
      have e : q (insert i I) = borderedFNTwistCoordinate i (q I) (-p.val.val.2 i) := by
        apply Subtype.ext
        refine Prod.ext rfl (funext fun j => ?_)
        by_cases hj : j = i <;> simp [q,borderedFNTwistCoordinate,hj,hi]
      have e' : (⟨q (insert i I),hq _⟩ : s) =
          ⟨borderedFNTwistCoordinate i (q I) (-p.val.val.2 i),sat _ (hq I) _ rfl⟩ :=
        Subtype.ext e
      rw [e',hinv (q I) (hq I),h]
  have e : (p.val.val.1,(0 : J → ℝ)) = (q Finset.univ).val := by simp [q]; rfl
  change a (p.val.val.1,0) = _
  rw [e,←h Finset.univ]
  exact (congrFun hea (q Finset.univ)).trans (congrFun hef ⟨_,hq _⟩)

end Trinion.Stock
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
