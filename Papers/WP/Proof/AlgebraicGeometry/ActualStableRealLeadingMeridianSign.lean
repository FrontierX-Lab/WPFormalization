import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceTupleOrbitCompleteness
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutMarkedEquivarianceBetween
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingSliceRecursion

/-! A single oriented meridian determines signs of all three boundaries of a free pair. -/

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


namespace Trinion

open FreeGroup (of)

def degree : FreeGroup Bool →* Multiplicative ℤ :=
  FreeGroup.lift fun _ => Multiplicative.ofAdd 1

theorem degree_conj {x y : FreeGroup Bool} (h : IsConj x y) :
    degree x = degree y := by
  obtain ⟨d,rfl⟩ := isConj_iff.mp h
  simp [mul_comm]

theorem positive (f : FreeGroup Bool →* FreeGroup Bool)
    (ha : IsConj (of true) (f (of true)))
    (hb : IsConj (of false) (f (of false)) ∨ IsConj (of false)⁻¹ (f (of false)))
    (hc : IsConj (of false * of true) (f (of false * of true)) ∨
      IsConj (of false * of true)⁻¹ (f (of false * of true))) :
    ∃ d, f = (MulAut.conj d).toMonoidHom := by
  have h1 := degree_conj ha
  rcases hb with h|h <;> rcases hc with k|k
  · exact WP.FreeGroupPeripheral.inner_of_preserves_peripheral_classes f h ha k
  all_goals
    have hk := degree_conj k
    rw [map_mul f,map_mul degree (f _) (f _),← degree_conj h,← h1] at hk
    have eq := congrArg Multiplicative.toAdd hk
    norm_num [degree] at eq

end Trinion

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
