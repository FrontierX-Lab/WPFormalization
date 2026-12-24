import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingEdgeCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingAnchorWords

/-! A trivalent cusp vertex cannot also carry a loop if there is another edge. -/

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


open WP.V5.Local.Statements
namespace Full

theorem cusp_side {n r : ℕ} (D : MulticurveCutData n r) (hc : D.ConnectedWithin Finset.univ)
    (i : Fin n) (hn : D.boundaryCount (D.cuspVertex i) = 3) (hr : 1 < r ∨ 1 < n)
    (e : Fin r) {s t : Fin 2} (hs : D.edgeVertex (e, s) = D.cuspVertex i)
    (ht : D.edgeVertex (e, t) = D.cuspVertex i) : s = t := by
  by_contra hne
  have h : ∀ u, D.edgeVertex (e,u) = D.cuspVertex i := by
    intro u
    have h' : u = s ∨ u = t := by omega
    rcases h' with h'|h' <;> rw [h'] <;> assumption
  let x : D.Boundary (D.cuspVertex i) := .inl ⟨i,rfl⟩
  let y : D.Boundary (D.cuspVertex i) := .inr ⟨(e, s),hs⟩
  let z : D.Boundary (D.cuspVertex i) := .inr ⟨(e, t),ht⟩
  have hyz : y ≠ z := fun he => hne (Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj he))).2
  let U := Trinion.triple x y z (by simp [x,y]) (by simp [x,z]) hyz hn
  have he {a : Fin r} {u : Fin 2} (ha : D.edgeVertex (a,u) = D.cuspVertex i) : a = e := by
    obtain ⟨b,hb⟩ := U.surjective (.inr ⟨(a,u),ha⟩)
    fin_cases b
    · cases hb
    · exact (Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj hb))).1.symm
    exact (Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj hb))).1.symm
  have hv (v : Fin D.components) : v = D.cuspVertex i := by
    have hv' := hc.2 (D.cuspVertex i) (Finset.mem_univ _) v (Finset.mem_univ _)
    induction hv' with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨_,_,a,⟨h₁,h₂⟩|⟨h₁,h₂⟩⟩ := hstep
      · rw [← h₂,he (h₁.trans ih),h]
      rw [← h₂,he (h₁.trans ih),h]
  have hu (j : Fin n) : j = i := by
    obtain ⟨b,hb⟩ := U.surjective (.inl ⟨j,hv (D.cuspVertex j)⟩)
    fin_cases b
    · exact (Subtype.mk.inj (Sum.inl.inj hb)).symm
    · cases hb
    cases hb
  rcases hr with hr|hr
  swap
  · have hn' := (hu ⟨0,by omega⟩).trans (hu ⟨1,by omega⟩).symm
    cases hn'
  have h' (a : Fin r) : a = e := he (hv (D.edgeVertex (a,0)))
  have h₀ := (h' ⟨0,by omega⟩).trans (h' ⟨1,by omega⟩).symm
  cases h₀

end Full
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
