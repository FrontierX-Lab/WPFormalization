import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingSewnTransport

/-! The area of the sewn parent follows from its original labelled cut. -/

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
variable {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}

namespace Trinion.Sewn
open WP.V5.Local.Statements WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.Geometry.HyperbolicModel.Axial
variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

theorem area_of_graph {g : ℕ} (A : Fin r → PSLAxis R.val) (hA : IsSimpleCut R.val A)
    (D : MulticurveCutData n r) (I : D.Isomorphism (data l P A hA))
    (he : (∑ c, D.genus c) + r + 1 = g + D.components) :
    (WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ).toReal =
      2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2) := by
  let hf := actual_reference_native_finite_area R l
  let E := data l P A hA
  let κ := prescribedNativeTuple R.val l A
  have hκ := prescribedNativeTuple_simple_disjoint R.val l A hA
  have he' : (∑ c, E.genus c) + r + 1 = geometricGenus l.group hf + E.components :=
    cut_euler l.group κ hκ.1 hκ.2.1 hκ.2.2 hf (peripheralCuspClassEquiv R.val l P)
  have hsum : (∑ c, D.genus c) = ∑ c, E.genus c :=
    Fintype.sum_equiv I.vertexEquiv _ _ (fun c => (I.genus_eq c).symm)
  have hcount : D.components = E.components := by
    simpa using Fintype.card_congr I.vertexEquiv
  rw [hsum,hcount] at he
  have hg : geometricGenus l.group hf = g := Nat.add_right_cancel (he'.symm.trans he)
  have h := negativeEuler_eq l.group hf
  change negativeEuler l.group hf + 2 =
    2 * geometricGenus l.group hf + Nat.card (ParabolicCuspClass l.group) at h
  rw [hg,actual_cuspClass_card R.val l P] at h
  have h' : (negativeEuler l.group hf : ℝ) + 2 = 2 * (g : ℝ) + n := by exact_mod_cast h
  rw [geometric_gauss_bonnet l.group hf,ENNReal.toReal_ofReal (by positivity),
    ← h',add_sub_cancel_right]

end Trinion.Sewn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
