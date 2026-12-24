import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalCuspFlip

/-! A geometric marking can reverse the seam of a one-holed torus. -/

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

open WP.V5.Local.WordMinimum WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing
open WP.V5.Task2.CriticalMoving.Joint (lift_action)
local notation "Δ" => SL2Lift.group l
local notation "β" => peripheralCuspClassEquiv Γ l (Fixed.P S)

include hr hn l in
theorem reverse_map : ∃ f : S.M.geometricAut, ∃ d : Deck Γ,
    f.val (K.axis 0).deck = d * (K.axis 0).deck⁻¹ * d⁻¹ := by
  let T := K.data l
  have hu (a b : Fin T.components) : a = b := by
    have h : T.components = 1 := unique_component K hr hn l
    exact Fin.ext (by omega)
  let I : T.Isomorphism T :=
    ⟨Equiv.refl _,fun _ => true,fun _ => rfl,fun _ => rfl,fun _ _ => hu _ _⟩
  let κ := prescribedNativeTuple Γ l K.axis
  have hκ := prescribedNativeTuple_simple_disjoint Γ l K.axis K.simple
  have hf := actual_reference_native_finite_area S.Source l
  obtain ⟨H,F,N,hF,hProj,hAct,hAxes,_,hCusp⟩ :=
    exists_marked_original_regluing_with_reference_pants Δ Δ κ hκ.1 hκ.2.1 hκ.2.2 hf β
      κ hκ.1 hκ.2.1 hκ.2.2 hf β I
      (fun v => ⟨_,_,⟨actualWPPants _ _ (K.stable l v)⟩⟩)
  let f := l.equivalence.symm.trans (N.trans l.equivalence)
  have hGeo : GeometricMarkingChange S.P f := mark_cusps l F N hF hAct hCusp
  let q : S.M.geometricAut := ⟨f,(S.M.geometric_mem f).mpr hGeo⟩
  let U := Classes.representative Δ (κ 0)
  have hAxis := original_oriented_seam_deck_readout Δ Δ (κ 0) (κ 0) (I.flip 0) F N hAct
    (fun t => (hProj (U.axis t)).trans (hAxes 0 t))
  exact ⟨q,axis_flip l (K.axis 0) N hAxis⟩


end Trinion.Single
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
