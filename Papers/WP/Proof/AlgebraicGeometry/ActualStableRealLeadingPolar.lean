import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingPhysicalSide

/-! Orient every simple neck toward the chamber so all the twist generators fix the based label. -/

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

open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial

open FreeGroup (of)

open WP.V5.Local.BorderedWP.TraceCoordinates WP.V5.Spectral.Classical

local notation "Γ" => S.Source.val
variable {K : NeckCut S r w} {D : MulticurveCutData S.n r} {i : Fin S.n}

structure Polar (K : NeckCut S r w) where
  axis : Fin r → PSLAxis Γ
  signed : ∀ e, pslConjugateOrInverse (K.axis e).deck (axis e).deck
  period : ∀ e, (K.axis e).period = (axis e).period
  wall : ∀ e, axisWall (axis e) = axisWall (K.axis e)
  left : ∀ e, ∀ D : CutSides (axis e), MarkedAt.Left (S := S) (w := w) (axis e) D

theorem Based.polar (h : Based K) : Nonempty (Polar K) := by
  have hh (e : Fin r) : ∃ a : PSLAxis Γ,
      pslConjugateOrInverse (K.axis e).deck a.deck ∧
      (K.axis e).period = a.period ∧ axisWall a = axisWall (K.axis e) ∧
      ∀ D : CutSides a, MarkedAt.Left (S := S) (w := w) a D := by
    obtain ⟨M⟩ := h.marked e
    by_cases hl : ∀ D : CutSides (K.axis e), MarkedAt.Left (S := S) (w := w) (K.axis e) D
    · exact ⟨K.axis e,(@pslConjugateOrInverse_equivalence Γ).refl _,rfl,rfl,hl⟩
    obtain ⟨D,hD⟩ := not_forall.mp hl
    refine ⟨reversed (K.axis e),⟨1,Or.inr ?_⟩,rfl,reversed_wall _,fun E => ?_⟩
    · simp [reversed]
    by_contra hE
    exact opposite_right _ D E M.z (M.right _ rfl D hD) (M.right _ (reversed_wall _) E hE)
  choose a h₁ h₂ h₃ h₄ using hh
  exact ⟨⟨a,h₁,h₂,h₃,h₄⟩⟩

namespace Polar

variable (T : Polar K)

theorem simple : IsSimpleCut Γ T.axis := by
  constructor
  · exact fun e => marked_axis_simple_of_same_class (K.axis e) (T.axis e)
      (T.signed e) (T.period e) (K.simple.1 e)
  intro e f hef
  have he (j : Fin r) : pslAxisTrace Γ (T.axis j) = pslAxisTrace Γ (K.axis j) :=
    congrArg (fun s => WP.V5.Local.Representation.projection Γ '' s) (T.wall j)
  rw [he,he]
  exact K.simple.2 e f hef

def cut : NeckCut S r w where
  a := K.a
  b := K.b
  names := K.names
  axis := T.axis
  simple := T.simple
  neck e := (@pslConjugateOrInverse_equivalence Γ).trans (K.neck e) (T.signed e)

theorem supported (P : T.cut.Completion) : (T.cut.selected P).Supported := by
  intro j
  let e := (T.cut.selected P).slot.symm (.inl j)
  have he : P.val.axis e = T.axis j := T.cut.selected_axis P j
  have h : ∀ D : CutSides (P.val.axis e), MarkedAt.Left (S := S) (w := w) (P.val.axis e) D := by
    rw [he]
    exact T.left j
  exact h (P.val.sides e)

end Polar
end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
