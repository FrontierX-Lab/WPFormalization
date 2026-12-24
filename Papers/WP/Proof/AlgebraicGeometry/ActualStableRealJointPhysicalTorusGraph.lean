import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalReverseWord

/-! The unique labelled graph of a one-holed torus determines a single word orbit. -/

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


include hr hn in
theorem iso_exists (K' : NeckCut S 1 w') :
    Nonempty ((K.data l).Isomorphism (K'.data l)) := by
  have h := unique_component K hr hn l
  have h' := unique_component K' hr hn l
  have hu (a b : Fin (K'.data l).components) : a = b := Fin.ext (by omega)
  let e : Fin (K.data l).components ≃ Fin (K'.data l).components :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_fin,h,h'])
  exact ⟨⟨e,fun _ => false,fun c => by
    rw [(trivalent K hr l _).1,(trivalent K' hr l _).1],fun _ => hu _ _,fun _ _ => hu _ _⟩⟩

include hr hn l in
theorem same_orbit (K' : NeckCut S 1 w') (i : Fin S.n) (hA : RootMatch K K')
    (ha' : pslConjugateOrInverse (S.P.generator i) K'.a)
    (hb : pslConjugateOrInverse (K.axis 0).deck K.b)
    (hb' : pslConjugateOrInverse (K'.axis 0).deck K'.b) : ∃ u : S.G, u • w = w' := by
  obtain ⟨I⟩ := iso_exists K hr hn l K'
  obtain ⟨f,_,_,hf⟩ := matched 0 l I
  rcases classify_move K hr hn l K' i hA ha' hb hb' f (hf 0) with h|h
  · exact ⟨_,h⟩
  obtain ⟨v,hv⟩ := reverse_word K' hr hn l i ha' hb'
  exact ⟨v⁻¹ * mappingClassOf S.P S.M f,by rw [mul_smul,h,← hv,inv_smul_smul]⟩


end Trinion.Single
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
