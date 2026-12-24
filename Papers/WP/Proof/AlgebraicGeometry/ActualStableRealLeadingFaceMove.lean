import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingRecoverPair

/-! An ordered unoriented cut match transports the whole tree of lifted chambers. -/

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

theorem axial_signed (u : PSLAxis Γ) {x : Deck Γ}
    (h : pslConjugateOrInverse u.deck x) : IsAxial (x : PSL2) := by
  have hA (v : PSLAxis Γ) : IsAxial (v.deck : PSL2) :=
    ⟨v.axis,v.isometry,v.period,v.period_pos,v.translates⟩
  obtain ⟨d,rfl|rfl⟩ := h
  · exact hA (signedTranslatedPSLAxis u d false)
  exact hA (signedTranslatedPSLAxis u d true)

theorem between (i₀ : Fin r) (f : S.M.geometricAut)
    (h : ∀ i, pslConjugateOrInverse (K'.axis i).deck (f.val (K.axis i).deck)) :
    ∃ E : Vertex Γ K.axis ≃ Vertex Γ K'.axis, ∀ (g : Deck Γ) v,
      E (g • v) = f.val g • E v := by
  obtain ⟨_,F,hF,hG⟩ := ((S.M.geometric_mem _).mp f.property)
  obtain ⟨b,hb,hs⟩ := exists_geometrically_transported_simple_axes Γ Γ K.axis K.simple f.val F hG
    (fun i => axial_signed (S := S) (K'.axis i) (h i))
  obtain ⟨E,hE,_⟩ := exists_original_transported_chamber_equiv Γ Γ K.axis b K.simple hs
    i₀ f.val hb S.Source.property.2 F hF hG
  obtain ⟨D,_,hD,_⟩ := original_cut_chambers_of_equal_traces Γ b K'.axis fun i =>
    pslAxisTrace_eq_of_conjugateOrInverse _ _ (by rw [hb]; exact h i)
  refine ⟨E.trans D,fun g v => ?_⟩
  exact (congrArg D (hE g v)).trans (hD _ _)

theorem matched (i₀ : Fin r) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (e : (K.data l).Isomorphism (K'.data l)) :
    ∃ f : S.M.geometricAut, ∃ E : Vertex Γ K.axis ≃ Vertex Γ K'.axis,
      (∀ (g : Deck Γ) v, E (g • v) = f.val g • E v) ∧
      ∀ i, pslConjugateOrInverse (K'.axis i).deck (f.val (K.axis i).deck) := by
  obtain ⟨u,hu⟩ :=
    original_reference_tuples_same_orbit_of_native_cut_isomorphism_with_reference_pants
      S.Source S.P l K.axis K'.axis K.simple K'.simple S.M e
      (fun v => ⟨_,_,⟨actualWPPants _ _ (K.stable l v)⟩⟩)
  let _ := S.M.inner_normal
  obtain ⟨f,hf⟩ : ∃ f, mappingClassOf S.P S.M f = u := QuotientGroup.mk'_surjective S.M.inner _
  have hh (i : Fin r) : pslConjugateOrInverse (K'.axis i).deck (f.val (K.axis i).deck) := by
    have he := hu i
    rw [← hf,markingClassOf_referenceWordClass] at he
    exact (referenceWordClass_eq_iff _ _).mp he.symm
  obtain ⟨E,hE⟩ := between (K := K) (K' := K') i₀ f hh
  exact ⟨f,E,hE,hh⟩

end Trinion

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
