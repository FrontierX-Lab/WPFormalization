import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTorusBox
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTorusEnergy
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferOrdered

/-! Align the new cusps and old labels in the order of the iterated forgetful maps. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open Set Function
open scoped UpperHalfPlane MatrixGroups
open Leading Leading.Fixed Leading.Fixed.Trinion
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

open Graft Physical.Surgery WP.V5.Local.BasedCarrier
open scoped ENNReal
namespace Torus

open PairList Sweep Cutting WP.Analysis.DifferentialPolynomials
open ComplexEtale ComplexEtale.Forget
variable {g n : ℕ} (hg : 3 ≤ g) (q : List (Fin n × ℝ))
local notation "r₀" => q.map Prod.snd
local notation "K₀" => Fin (r₀).length
local notation "u₀" => Fin (n + q.length)
def oldLabel (i : K₀) : Fin n :=
  (q.map Prod.fst).get ⟨i.val,by simpa using i.isLt⟩

theorem old_injective (hd : (q.map Prod.fst).Nodup) : Injective (oldLabel q) := by
  intro i j he
  unfold oldLabel at he
  have hk := congrArg Fin.val ((List.nodup_iff_injective_get.mp hd) he)
  exact Fin.ext hk

def orderedPairs (hd : (q.map Prod.fst).Nodup) :
    PairList.Pairs (Graft.root hg (n + q.length)) (r₀).length where
  toFun x := ⟨show u₀ from if x.2 then
    ⟨q.length + (oldLabel q x.1).val,by have := (oldLabel q x.1).isLt; omega⟩
    else ⟨x.1.val,by
      have : x.1.val < q.length := by simpa using x.1.isLt
      omega⟩,rfl⟩
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    have hu := congrArg (fun z => (z.val : Fin (n + q.length)).val) he
    have hi : i.val < q.length := by simpa using i.isLt
    have hj : j.val < q.length := by simpa using j.isLt
    cases a <;> cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hu
    · exact Prod.ext (Fin.ext hu) rfl
    · omega
    · omega
    exact Prod.ext (old_injective q hd (Fin.ext (Nat.add_left_cancel hu))) rfl

theorem ordered_labels (hd : (q.map Prod.fst).Nodup) (i : K₀) :
    ((orderedPairs hg q hd (i,false)).val : u₀).val = i.val ∧
    ((orderedPairs hg q hd (i,true)).val : u₀).val = q.length + (oldLabel q i).val :=
  ⟨rfl,rfl⟩

end Torus

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
