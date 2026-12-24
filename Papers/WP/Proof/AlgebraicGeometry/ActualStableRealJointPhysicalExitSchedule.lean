import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalExitEnds

/-! Labelled pants on the reference surface, including when both ends are cusps. -/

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

local notation "Γ" => S.Source.val
variable {K : NeckCut S r w}

open WP.V5.Local.BasedCarrier
variable {w' : S.Words} {K' : NeckCut S r w'}

open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local.Statements


variable {i j : Fin S.n}
theorem Ends.contacts (h : Ends S i j w) (U : NeckCut S 1 w) :
    Star.Contacts U.extend.D i (fun t : Fin 2 => if t = 0 then i else j) := by
  have ha := h.root U
  have hb := h.other U
  have hp := based_at U ha (Or.inl (cusp U.b ⟨_,hb⟩)) (by decide)
  have hinj : Injective (fun t : Fin 2 => if t = 0 then i else j) := by
    intro r t
    fin_cases r <;> fin_cases t <;> simp [h.ne,h.ne.symm]
  refine ⟨hinj,?_,hp.half ha,rfl,?_⟩
  · intro t
    split
    · rfl
    exact hp.second ha hb
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨P,hP⟩ := U.extends_axes l
  exact Full.small ⟨P⟩ l U (U.inclusion l) hP i ha
    (Or.inl (cusp U.b ⟨_,hb⟩)) (by decide) _ hinj rfl
    (by intro t; split <;> first | exact Or.inl rfl | exact Or.inr hb)

variable {L : List ℝ} (B : BoundaryList S i L) (v : Other L)

theorem Ends.schedule (h : Ends S i (B.get v).val w) (U : NeckCut S 1 w) :
    ∃ F : Enumeration U.extend.D 1,
      Schedule S i U.extend.D (exterior S.g v.val L ∘ LengthView.one.read) F := by
  have hh := h.contacts U
  apply Star.exit_schedule B (U.star hh) hh.count.1 v
  intro t
  rw [hh.old_iff]
  constructor
  · rintro ⟨d,hd'⟩
    split at hd'
    · exact Or.inl hd'.symm
    exact Or.inr hd'.symm
  rintro (rfl|rfl)
  · exact ⟨0,rfl⟩
  exact ⟨1,rfl⟩


theorem Ends.placement (h : Ends S i (B.get v).val w) :
    Nonempty (Placement S ray (exterior S.g v.val L) w Prod.snd) := by
  have hh (U : NeckCut S 1 w) :=
    based_at U (h.root U) (Or.inl (cusp U.b ⟨_,h.other U⟩)) (by decide)
  obtain ⟨T⟩ := (hh h.realized.some).polar
  have hx := h.schedule B v T.cut
  obtain ⟨P,hP⟩ := (Stock.compares S).1 T.cut T.supported i hx.choose hx.choose_spec.root
  exact ExitSlices.placement ⟨T.cut,P,T.supported P,
    (hP.ordered hx.choose_spec).piecewise (hh T.cut) (h.root T.cut)⟩

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
