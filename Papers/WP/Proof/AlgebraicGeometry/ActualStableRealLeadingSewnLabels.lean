import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMarkedBendCut

/-! Compare labelled physical cuts along a signed complete marking. -/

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

def data (P : PeripheralSystem R.val n)
    (A : Fin r → PSLAxis R.val) (h : IsSimpleCut R.val A) : MulticurveCutData n r :=
  let κ := prescribedNativeTuple R.val l A
  let hκ := prescribedNativeTuple_simple_disjoint R.val l A h
  cutData l.group κ hκ.1 hκ.2.1 hκ.2.2 (actual_reference_native_finite_area R l)
    (peripheralCuspClassEquiv R.val l P)

variable {T : CofiniteSurfaceGroup} {Q : PeripheralSystem T.val n}
  (k : SL2Lift (Deck T.val)) [DiscreteTopology k.group] [IsCancelSMul k.group ℍ]

theorem signed_cusp (f : Deck R.val ≃* Deck T.val) (j : Fin n)
    (h : pslConjugateOrInverse (Q.generator j) (f (P.generator j))) :
    ∃ (p : primitiveParabolics l.group) (q : primitiveParabolics k.group) (d : Deck T.val),
      peripheralCuspClassEquiv R.val l P j = Quotient.mk (parabolicCuspSetoid l.group) p ∧
      peripheralCuspClassEquiv T.val k Q j = Quotient.mk (parabolicCuspSetoid k.group) q ∧
      IsParabolicPSL (l.equivalence p.val : PSL2) ∧
      f (l.equivalence p.val) = d * k.equivalence q.val * d⁻¹ := by
  let p := peripheralPrimitive R.val l P j
  let q := peripheralPrimitive T.val k Q j
  have hp : l.equivalence p.val = P.generator j := l.equivalence.apply_symm_apply _
  have hq : k.equivalence q.val = Q.generator j := k.equivalence.apply_symm_apply _
  have hpar : IsParabolicPSL (l.equivalence p.val : PSL2) := hp.symm ▸ P.parabolic j
  obtain ⟨d,hd|hd⟩ := h
  · exact ⟨p,q,d,rfl,rfl,hpar,by rwa [hp,hq]⟩
  let q' : primitiveParabolics k.group := ⟨q.val⁻¹,inv_ne_one.mpr q.property.1,
    by rw [Subgroup.coe_inv,Uniqueness.trace_inv]; exact q.property.2.1,by
      intro b m hm he
      apply q.property.2.2 b⁻¹ m hm
      rw [inv_pow,he,inv_inv]⟩
  have he : peripheralCuspClassEquiv T.val k Q j = Quotient.mk (parabolicCuspSetoid k.group) q' :=
    (parabolicCuspClass_eq_iff k.group q q').mpr ⟨1,Or.inr (by simp [q'])⟩
  refine ⟨p,q',d,rfl,he,hpar,?_⟩
  change f (l.equivalence p.val) = d * k.equivalence q.val⁻¹ * d⁻¹
  rwa [map_inv,hp,hq]

end Trinion.Sewn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
