import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalTorusGenerated

/-! Read all powers of a native twist in the actual FN chart. -/

noncomputable section
set_option autoImplicit false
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
variable {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}

namespace Trinion.Single

open FreeGroup (of)

local notation "Γ" => Subtype.val (Fixed.Source S)
variable (K : NeckCut S 1 w)

open WP.V5.Local.BasedCarrier
variable {w' : S.Words} {K' : NeckCut S r w'}

open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local.Statements


variable (hr : pantsDimension S.g S.n = 1) (hn : S.n = 1)
variable (l : SL2Lift (Deck S.Source.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]


variable {B : S.Decomposition} {i : Fin (pantsDimension S.g S.n)}

theorem power_acts (F : BorderedWP.ClassicalFNCoordinates B S.L)
    {u : S.G} (hu : NativePeriod B i 1 u) (m : ℤ) (x : S.X) :
    F.chart ((u ^ m) • x) =
      borderedFNTwistCoordinate i (F.chart x) (m • (F.chart x).val.1 i) := by
  let t (n : ℤ) := F.chart.symm
    (borderedFNTwistCoordinate i (F.chart x) (n • (F.chart x).val.1 i))
  have he (n : ℤ) : u • t n = t (n + 1) := by
    apply F.chart.injective
    unfold t
    rw [hu.acts F,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
    apply Subtype.ext
    refine Prod.ext rfl (funext fun j => ?_)
    by_cases h : j = i <;> simp [h,borderedFNTwistCoordinate,add_smul,add_assoc]
  have hp (n : ℤ) : u ^ (n + 1) = u * u ^ n := by rw [add_comm,zpow_add,zpow_one]
  apply F.chart.eq_symm_apply.mp
  change (u ^ m) • x = t m
  induction m using Int.induction_on with
  | zero =>
    rw [zpow_zero,one_smul]
    apply F.chart.injective
    unfold t
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    refine Prod.ext rfl (funext fun j => ?_)
    simp [borderedFNTwistCoordinate]
  | succ n ih => rw [hp,mul_smul,ih,he]
  | pred n ih =>
    apply MulAction.injective u
    dsimp only
    rw [← mul_smul,← hp,he,sub_add_cancel,ih]

theorem period_eq {H : Subgroup S.G} (h : Actual (S := S) H)
    (F : BorderedWP.ClassicalFNCoordinates B S.L) {u v : H} {m : ℤ}
    (hu : NativePeriod B i 1 u.val) (hv : NativePeriod B i m v.val) : u ^ m = v := by
  let x := F.chart.symm ⟨(fun _ => 1,fun _ => 0),fun _ => zero_lt_one⟩
  apply h.free x
  apply F.chart.injective
  change F.chart ((u ^ m : H).val • x) = F.chart (v.val • x)
  rw [Subgroup.coe_zpow,power_acts F hu,hv.acts F]


end Trinion.Single
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
