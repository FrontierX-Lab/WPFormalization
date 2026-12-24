import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingFaceLabel

/-! All the actual gap representatives share the same oriented root meridian. -/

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

theorem preserved (x : Deck Γ) (h : labelled S.P x) (f : S.M.geometricAut) :
    IsConj x (f.val x) := by
  obtain ⟨i,u,h⟩ := h
  obtain ⟨d,hd⟩ := ((S.M.geometric_mem _).mp f.property).1 i
  refine isConj_iff.mpr ⟨f.val u * d * u⁻¹,?_⟩
  rcases h with rfl|rfl <;> simp only [map_mul,map_inv,hd] <;> group

theorem cusp (x : Deck Γ) (h : labelled S.P x) : IsParabolicPSL (x : PSL2) := by
  obtain ⟨i,u,h⟩ := h
  apply (S.P.complete _).mpr
  rcases h with rfl|rfl
  · exact ⟨i,u,1,one_ne_zero,by simp⟩
  exact ⟨i,u,-1,by decide,by simp⟩

def RootMatch (K : NeckCut S r w) (K' : NeckCut S r w') : Prop :=
  IsParabolicPSL (K'.a : PSL2) ∧ ∀ f : S.M.geometricAut, IsConj K'.a (f.val K.a)

theorem root_match {x y z : Deck Γ} (h : labelled S.P x)
    (hx : label x y = w) (hy : label x z = w') : RootMatch K K' := by
  obtain ⟨d,hd,_⟩ := label_eq.mp (hx.trans K.names.symm)
  obtain ⟨e,he,_⟩ := label_eq.mp (hy.trans K'.names.symm)
  refine ⟨cusp _ (he.symm ▸ labelled_conj h e),fun f => ?_⟩
  have ha : IsConj x K.a := isConj_iff.mpr ⟨d,hd.symm⟩
  have hb : IsConj x K'.a := isConj_iff.mpr ⟨e,he.symm⟩
  exact hb.symm.trans ((preserved x h f).trans (f.val.toMonoidHom.map_isConj ha))

variable (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)
local notation "D" => census hS hd i σ

theorem root_edges (e t : (D).Edge) (K : NeckCut S 1 ((D).edgeCode e))
    (K' : NeckCut S 1 ((D).edgeCode t)) : RootMatch K K' := by
  obtain ⟨x,y,h,hx,_⟩ := ((D).signed_edge e).choose_spec.1
  obtain ⟨a,b,k,ha,_⟩ := ((D).signed_edge t).choose_spec.1
  have he : x = a := (D).negative_eq hx ha
  subst a
  exact root_match (negative_label σ _ _ _ hx) h k

theorem root_bends (e t : (D).Bend) (K : NeckCut S 2 ((D).bendCode e))
    (K' : NeckCut S 2 ((D).bendCode t)) : RootMatch K K' := by
  obtain ⟨x,y,h,hx⟩ := (D).bend_inner e
  obtain ⟨a,b,k,ha⟩ := (D).bend_inner t
  have he : x = a := (D).negative_eq hx.1 ha.1
  subst a
  exact root_match (negative_label σ _ _ _ hx.1) h k

end Trinion

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
