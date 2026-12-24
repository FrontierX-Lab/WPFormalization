import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingCoarseRoot

/-! Each signed simple cut already determines a fully ordered trinion. -/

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

variable (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)
local notation "D" => census hS hd i σ

theorem edge_contacts (e : (D).Edge) (K : NeckCut S 1 ((D).edgeCode e)) :
    Star.Contacts K.extend.D i (fun j : Fin 2 => if j = 0 then i else (D).destination e) := by
  have ha := edge_root hS hd i σ e K
  have hb := second_label hS hd i σ e K
  have hp := based_at K ha (Or.inl (cusp K.b ⟨_,hb⟩)) (by decide)
  refine ⟨?_,?_,hp.half ha,rfl,edge_small hS hd i σ e K⟩
  · intro j k
    fin_cases j <;> fin_cases k <;> simp [(D).other e,Ne.symm ((D).other e)]
  intro j
  split
  · rfl
  exact hp.second ha hb

theorem bend_contacts (e : (D).Bend) (K : NeckCut S 2 ((D).bendCode e)) :
    Star.Contacts K.extend.D i (fun _ : Fin 1 => i) := by
  have ha := bend_root hS hd i σ e K
  have hp := based_at K ha (Or.inr (by decide)) (by decide)
  exact ⟨fun a b _ => Subsingleton.elim a b,fun _ => rfl,hp.half ha,rfl,
    bend_small hS hd i σ e K⟩

theorem edge_three (e : (D).Edge) (K : NeckCut S 1 ((D).edgeCode e)) :
    Nonempty (Three K K.extend.D i) := by
  have h := edge_contacts hS hd i σ e K
  have hh : K.extend.D.cuspVertex ((D).destination e) = K.extend.D.cuspVertex i := h.cusp 1
  obtain ⟨s,hs⟩ := h.incident 0
  have eq := @pslConjugateOrInverse_equivalence Γ
  refine ⟨⟨.inl ⟨i,rfl⟩,.inl ⟨(D).destination e,hh⟩,.inr ⟨(0,s),hs⟩,
    ?_,(by intro hc; cases hc),(by intro hc; cases hc),h.count.1,h.count.2,
      eq.symm (edge_root hS hd i σ e K),eq.symm (second_label hS hd i σ e K),?_⟩⟩
  · intro he
    exact (D).other e (Subtype.mk.inj (Sum.inl.inj he)).symm
  change pslConjugateOrInverse _ (K.axis 0).deck
  simpa using K.neck 0

theorem bend_three (e : (D).Bend) (K : NeckCut S 2 ((D).bendCode e)) :
    Nonempty (Three K K.extend.D i) := by
  have h := bend_contacts hS hd i σ e K
  obtain ⟨s,hs⟩ := h.incident 0
  obtain ⟨t,ht⟩ := h.incident 1
  have eq := @pslConjugateOrInverse_equivalence Γ
  refine ⟨⟨.inl ⟨i,rfl⟩,.inr ⟨(0,s),hs⟩,.inr ⟨(1,t),ht⟩,
    (by intro hc; cases hc),(by intro hc; cases hc),?_,h.count.1,h.count.2,
      eq.symm (bend_root hS hd i σ e K),?_,?_⟩⟩
  · intro he
    exact Fin.zero_ne_one (Prod.mk.inj (Subtype.mk.inj (Sum.inr.inj he))).1
  · change pslConjugateOrInverse _ (K.axis 0).deck
    simpa using K.neck 0
  change pslConjugateOrInverse _ (K.axis 1).deck
  simpa using K.neck 1

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
