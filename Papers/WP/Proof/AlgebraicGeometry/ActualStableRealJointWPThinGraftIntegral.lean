import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinGraftSewing

/-! The actual and unweighted joint short-word mass integrates the child event. -/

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
namespace Graft


open scoped ENNReal

variable {S : Fixed} {w : S.Words} (K : NeckCut S 1 w)
open MeasureTheory Filter
local notation "ℓ" => classicalLift (Deck S.Source.val) S.Source.val.property.2
local instance disc : DiscreteTopology (ℓ).group :=
  classicalLift_discrete (Deck S.Source.val) S.Source.val.property.2
local instance free : IsCancelSMul (ℓ).group ℍ :=
  classicalLift_free (Deck S.Source.val) S.Source.val.property.2

variable (P : Enumeration K.extend.D 1)
local notation "res" x:max => P.residual (K.stable ℓ) S.L S.hp x
local notation "kid" x:max => ((res x).kids 0)
local notation "T₀" => kid (positiveOnes 1)

variable {i j : Fin S.n} {R : ℝ}
    (hi : S.L i = 0) (hj : S.L j = 0) (h : Ends S i j w) (hR : R ≤ ShortExit.bound)
    (hc : P.index P.root = K.extend.D.cuspVertex i)
    (u : ∀ D : K.Completion, (K.selected D).Supported)

def actual (S : Fixed) (D : Tests S) := S.ν (event D)

include hi hj h hR hc u in
theorem graft_mass (M : Markings ℓ K P)
    (B : Tests (T₀)) (hB : Invariant B) (hm : MeasurableSet B) :
    actual S (graft w R (liftWords ℓ K P M) B) = ∫⁻ t in Ioo 0 R,
      actual (kid (LengthView.one.put t)) B * ENNReal.ofReal t ∂Leading.ray := by
  obtain ⟨V,hV⟩ := Stock.aligned ℓ K P M
  let D : K.Completion :=
    ⟨V,fun d => (hV.neck d).trans ((K.extends_axes ℓ).choose_spec d).symm⟩
  let C := (exists_chart D.val).some
  let A := (K.selected D).outer C
  let rim := fun O : Offsets S => (K.selected D).outerRim O (u D)
  have he := fixed_read (V := LengthView.one) (pr := Prod.snd) ℓ K P M D.val hV C
    A.words rim (fun _ => funext (K.selected_axis D))
  refine (layer_integral hi hj h hR A (liftWords ℓ K P M) B hm).trans ?_
  rw [← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr_ae
  filter_upwards [LengthView.one.read_put] with t ht
  let x := LengthView.one.put t
  have ht' : x.val 0 = t := ht
  obtain ⟨O,hO⟩ := he x
  have hs := based_at K (h.root K) (Or.inl (cusp K.b ⟨_,h.other K⟩)) (by decide)
  have ho := funext (K.selected_axis D)
  obtain ⟨W⟩ := sewing_fixed ℓ K (O.changed A) P M 0 (rim O) ho rfl hO i hc hs (h.root K)
  have hh := layer_eq (Z := (res x).kids) hi hj h hR A (liftWords ℓ K P M) B t O
    (componentParts ℓ K (O.changed A) rfl P x) hB hm W
    (sewn_read ℓ K (O.changed A) P M (rim O) ho rfl hO)
  refine hh.trans ?_
  by_cases hr : t ∈ Ioo 0 R
  · rw [indicator_of_mem hr,indicator_of_mem (show x.val 0 ∈ Ioo 0 R by rwa [ht'])]
    exact congrArg (actual (kid x) B * ENNReal.ofReal ·) ht'
  rw [indicator_of_notMem hr,indicator_of_notMem (show x.val 0 ∉ Ioo 0 R by rwa [ht'])]

end Graft

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
