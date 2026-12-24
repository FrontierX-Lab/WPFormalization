import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingRootMeridian

/-! Recover the actual gap orbit from an isomorphism of the ordered physical cut graphs. -/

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

theorem second_label (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps) (e : (census hS hd i σ).Edge)
    (K : NeckCut S 1 ((census hS hd i σ).edgeCode e)) :
    pslConjugateOrInverse (S.P.generator ((census hS hd i σ).destination e)) K.b := by
  obtain ⟨x,y,h,hy⟩ := (census hS hd i σ).edge_destination e
  obtain ⟨d,_,hd⟩ := label_eq.mp (h.trans K.names.symm)
  obtain ⟨g,h|h⟩ := (returns_iff _ _).mp (hd.symm ▸ returns_conj hy d)
  · exact ⟨g,Or.inl h.symm⟩
  exact ⟨g,Or.inr (by rw [← inv_inj,← h]; group)⟩

theorem outer_orbit {K : NeckCut S 1 w} {K' : NeckCut S 1 w'}
    (P : Face K) (Q : Face K') (h : RootMatch K K')
    (j : Fin S.n) (hj : pslConjugateOrInverse (S.P.generator j) K.b)
    (hk : pslConjugateOrInverse (S.P.generator j) K'.b)
    (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (e : (K.data l).Isomorphism (K'.data l)) : ∃ u : S.G, u • w = w' := by
  obtain ⟨f,E,hE,hf⟩ := matched 0 l e
  have har := @pslConjugateOrInverse_equivalence S.Source.val
  have h₁ : pslConjugateOrInverse (K.b * K.a) (K.axis 0).deck := by
    simpa using K.neck 0
  have h₂ : pslConjugateOrInverse (K'.b * K'.a) (K'.axis 0).deck := by
    simpa using K'.neck 0
  have hB : pslConjugateOrInverse K'.b (f.val K.b) := by
    obtain ⟨d,hd⟩ := ((S.M.geometric_mem _).mp f.property).1 j
    exact har.trans (har.symm hk) (har.trans ⟨d,Or.inl hd⟩ (signed_move (S := S) f.val hj))
  have hp : IsParabolicPSL (K'.b : PSL2) := cusp _ ⟨j,hk⟩
  exact ⟨_,based P Q f E hE h.1 (Q.parabolic _ hp Q.fixed_b)
    (Q.axial 0 (har.symm h₂) (by rw [mul_smul,Q.fixed_a,Q.fixed_b])) (h.2 f) hB
    (signs (S := S) f.val h₁ h₂ (hf 0))⟩

theorem inner_orbit {K : NeckCut S 2 w} {K' : NeckCut S 2 w'}
    (P : Face K) (Q : Face K') (h : RootMatch K K')
    (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (e : (K.data l).Isomorphism (K'.data l)) : ∃ u : S.G, u • w = w' := by
  obtain ⟨f,E,hE,hf⟩ := matched 0 l e
  have har := @pslConjugateOrInverse_equivalence S.Source.val
  have k : pslConjugateOrInverse K.b (K.axis 0).deck := by simpa using K.neck 0
  have k' : pslConjugateOrInverse K'.b (K'.axis 0).deck := by simpa using K'.neck 0
  have t : pslConjugateOrInverse (K.b * K.a) (K.axis 1).deck := by simpa using K.neck 1
  have t' : pslConjugateOrInverse (K'.b * K'.a) (K'.axis 1).deck := by simpa using K'.neck 1
  exact ⟨_,based P Q f E hE h.1 (Q.axial 0 (har.symm k') Q.fixed_b)
    (Q.axial 1 (har.symm t') (by rw [mul_smul,Q.fixed_a,Q.fixed_b])) (h.2 f)
    (signs (S := S) f.val k k' (hf 0)) (signs (S := S) f.val t t' (hf 1))⟩

end Trinion

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
