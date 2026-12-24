import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingKindGraphAll

/-! The ordered profile of every stable star is realized by an actual gap. -/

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
namespace Trinion

variable {i : Fin S.n} {L : List ℝ}
local notation "Γ" => S.Source.val

theorem star_words {D : MulticurveCutData S.n 2} (T : Star S.g i D)
    (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
    (hn : D.boundaryCount (D.cuspVertex i) = 3) :
    ∃ (w : S.Words) (K : NeckCut S 2 w),
      Nonempty (K.extend.D.Isomorphism D) ∧ pslConjugateOrInverse (S.P.generator i) K.a := by
  let l₀ := classicalLift (Deck Γ) S.Source.val.property.2
  let _ : DiscreteTopology l₀.group := classicalLift_discrete (Deck Γ) S.Source.val.property.2
  let _ : IsCancelSMul l₀.group ℍ := classicalLift_free (Deck Γ) S.Source.val.property.2
  obtain ⟨A,hA,⟨φ⟩⟩ := Sewn.realize l₀ (actualWPPants S.g S.n S.hs) D st T.connected T.euler
  obtain ⟨w₀,K₀,h⟩ := cut_of_axes (S := S) A hA
  subst A
  change (K₀.data l₀).Isomorphism D at φ
  let U := pull_star l₀ K₀ T φ
  have hc : (K₀.data l₀).boundaryCount ((K₀.data l₀).cuspVertex i) = 3 := by
    rw [φ.boundaryCount_eq,φ.cusp_eq,hn]
  obtain ⟨a,b,ha,hb,hc'⟩ := ordered_generators l₀ K₀ U hc
  let K' : NeckCut S 2 (label a b) :=
    { a := a
      b := b
      names := rfl
      axis := K₀.axis
      simple := K₀.simple
      neck := by
        intro e
        fin_cases e
        · exact pslConjugateOrInverse_equivalence.symm hb
        exact pslConjugateOrInverse_equivalence.symm hc' }
  exact ⟨_,K',⟨φ⟩,ha⟩

theorem kind_words_all (B : BoundaryList S i L) (k : Kind S.g L) (h : k = none → 0 < S.g)
    (hk : ¬ vacant (kindData S.g L k)) :
    ∃ (w : S.Words) (K : NeckCut S 2 w) (T : Star S.g i K.extend.D),
      T.profile B = k ∧ pslConjugateOrInverse (S.P.generator i) K.a := by
  obtain ⟨D,T,st,hn,rfl⟩ := kind_graph_all B k h hk
  obtain ⟨w,K,⟨φ⟩,ha⟩ := star_words T st hn
  let l := classicalLift (Deck Γ) S.Source.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Γ) S.Source.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Γ) S.Source.val.property.2
  let U := pull_star l K T φ
  exact ⟨w,K,U,U.iso_profile B T φ,ha⟩

theorem kind_realized (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps) (B : BoundaryList S i L) (k : Kind S.g L)
    (h : k = none → 0 < S.g) (hk : ¬ vacant (kindData S.g L k)) :
    ∃ (e : (census hS hd i σ).Bend) (J : NeckCut S 2 ((census hS hd i σ).bendCode e)),
      cutKind hS hd i σ B e J = k := by
  obtain ⟨w,K,T,ht,hx⟩ := kind_words_all B k h hk
  obtain ⟨e,J,hJ⟩ := waist_cut hS hd i σ K hx
  have I : J.extend.D.Isomorphism K.extend.D := by rw [hJ]; exact .refl _
  exact ⟨e,J,((J.star (bend_contacts hS hd i σ e J)).iso_profile B T I).trans ht⟩

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
