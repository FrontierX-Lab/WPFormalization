import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingKindWords
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingWaistCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockRecursion

/-! The ordered signed cut census holds on the specified labelled reference. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift


namespace Fixed

open Trinion WP.V5.Local.Statements
variable {S : Fixed}

theorem ordered_sewing_at (hg : 2 ≤ S.g) (hS : ∀ i, 0 < S.L i)
    (hd : 0 < pantsDimension S.g S.n) {i : Fin S.n} {L : List ℝ}
    (σ : S.Reps) (B : BoundaryList S i L) : Nonempty (OrderedCuts hS hd i σ B) := by
  have h : SimpleWords hS hd i σ B := by
    have hr : 1 < pantsDimension S.g S.n := by unfold pantsDimension; omega
    refine ⟨edge_cut hS hd i σ,bend_cut hS hd i σ hr,?_⟩
    intro k hv
    obtain ⟨w,K,T,hk,hx⟩ := kind_words hg B k hv
    obtain ⟨e,J,hJ⟩ := waist_cut hS hd i σ K hx
    have I : J.extend.D.Isomorphism K.extend.D := by rw [hJ]; exact .refl _
    exact ⟨e,J,((J.star (bend_contacts hS hd i σ e J)).iso_profile B T I).trans hk⟩
  exact ⟨(h.matched (Stock.compares S)).ordered⟩

end Fixed

theorem ordered_sewing : OrderedSewing := by
  intro g hg x L _ hx hL
  let S := surface g hg x hx L hL
  obtain ⟨σ⟩ := exists_actual_reference_mixed_slice S.Source S.P (actualWPPants S.g S.n S.hs)
    S.L S.hp
  exact ⟨σ, Fixed.ordered_sewing_at (S := S) hg (surface_positive g hg x hx L hL)
    (surface_dimension g hg x hx L hL) σ (tailBoundary g hg x hx L hL)⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
