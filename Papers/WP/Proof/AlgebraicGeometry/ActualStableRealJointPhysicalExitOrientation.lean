import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalExitFaces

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

theorem labelled_inverse {p u : Deck Γ} (hu : pslConjugateOrInverse p u) :
    pslConjugateOrInverse p u⁻¹ := by
  obtain ⟨d,h|h⟩ := hu
  · exact ⟨d,Or.inr (by rw [h]; group)⟩
  exact ⟨d,Or.inl (by rw [h]; group)⟩

theorem labelled_signed {p u : Deck Γ} (hu : pslConjugateOrInverse p u) :
    IsConj u p ∨ IsConj u⁻¹ p := by
  obtain ⟨d,h|h⟩ := hu
  · exact Or.inl (isConj_iff.mpr ⟨d,h.symm⟩).symm
  exact Or.inr (isConj_iff.mpr ⟨d,by rw [h]; group⟩).symm

theorem Ends.either (h : Ends S i j w) (U : NeckCut S 1 w')
    (ha : pslConjugateOrInverse (S.P.generator i) U.a)
    (hb : pslConjugateOrInverse (S.P.generator j) U.b) :
    ∃ u : S.G, u • w = label U.a U.b ∨ u • w = label U.a⁻¹ U.b⁻¹ := by
  let V := h.realized.some
  have hsame : IsConj V.a U.a ∨ IsConj V.a U.a⁻¹ := by
    have eq := @pslConjugateOrInverse_equivalence Γ
    exact labelled_signed (eq.trans (eq.symm (h.root V)) ha) |>.imp IsConj.symm IsConj.symm
  rcases hsame with ht|ht
  · obtain ⟨u,hu⟩ := h.orbit (ends_of_cut U h.ne ha hb) V U ht
    exact ⟨u,Or.inl (hu.trans U.names.symm)⟩
  have he : pslConjugateOrInverse (U.b * U.a) (U.b⁻¹ * U.a⁻¹) :=
    ⟨U.b⁻¹,Or.inr (by group)⟩
  have hn : pslConjugateOrInverse (U.b⁻¹ * U.a⁻¹) (U.axis 0).deck :=
    (@pslConjugateOrInverse_equivalence Γ).trans
      (pslConjugateOrInverse_equivalence.symm he) (by simpa using U.neck 0)
  let T : NeckCut S 1 (label U.a⁻¹ U.b⁻¹) :=
    ⟨_,_,rfl,U.axis,U.simple,by intro t; fin_cases t; simpa using hn⟩
  have hh := ends_of_cut T h.ne (labelled_inverse ha) (labelled_inverse hb)
  obtain ⟨u,hu⟩ := h.orbit hh V T ht
  exact ⟨u,Or.inr hu⟩

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
