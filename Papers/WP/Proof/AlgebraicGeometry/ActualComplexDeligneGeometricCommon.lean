import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGeometricMove

/-! A common auxiliary quotient can be chosen with finite reduced zero
schemes and can avoid any additional finite set in the target fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace Evaluation

open Deligne.Split Deligne.Split.Vanishing ArbitraryLogarithmic

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {g n k l d u v : ℕ} {F G : StableMarkedCurveFamily ground g n}
    {x : Triple F} {y : Triple G} {p : Data x k l} {q : Data y k l}
    {a : F ≅ G} {c w : ℂ} {P : Resolved x k l c} {Q : Resolved y k l w}

theorem geometric_common (p : Data x k l) (q : Data y k l) (a : F ≅ G)
    (hr : 2 < 2 * g + n)
    (hc : Good p.cubic) (hd : Good p.quad) (he : Good q.cubic) (hf : Good q.quad)
    (S : Set G.prestable.curve) (hS : S.Finite) :
    ∃ h : Symbol.Comparison p q a, ∃ t : Data y h.u h.v,
      t.cubic = h.D ∧ t.quad = h.E ∧ Apart t.cubic t.quad ∧
      Geometric t.cubic ∧ Geometric t.quad ∧
      ∃ (L : Split.Divisor G 3) (M : Split.Divisor G 2),
        t.cubic.eqn = L.toCut.eqn ∧ t.quad.eqn = M.toCut.eqn ∧
          Disjoint S (Set.range L.f ∪ Set.range M.f) := by
  obtain ⟨L,M,t,ht,ht',h₁,h₂,h₃,hs,h₄,h₅⟩ :=
    common_auxiliary p q a hr hc hd he hf S hS
  have e := congrArg Cut.eqn ht
  have e' := congrArg Cut.eqn ht'
  exact ⟨⟨L.count,M.count,t.cubic,t.quad,h₁,h₂,hc,hd,h₄,h₅⟩,t,rfl,rfl,h₃,
    ⟨L,e⟩,⟨M,e'⟩,L,M,e,e',hs⟩

theorem geometric_comparison (P : Resolved x k l c) (Q : Resolved y k l w) (a : F ≅ G)
    (hr : 2 < 2 * g + n) :
    ∃ b : Normalized.Comparison P Q a, Geometric b.common.cubic ∧ Geometric b.common.quad := by
  obtain ⟨h,r,rd,re,rh,gc,gq,_⟩ := geometric_common P.norm.data Q.norm.data a hr
    P.norm.allowed.cubic P.norm.allowed.quad Q.norm.allowed.cubic Q.norm.allowed.quad
    ∅ Set.finite_empty
  obtain ⟨b,g₁,g₂,bd,be,hb,ub⟩ :=
    Normalized.prepare r (P.hH.move a) (P.hI.move a)
      (Normalized.allowed_move (y := y) a P.norm.allowed)
      ((Normalized.incoming_move a P.norm.allowed).trans P.norm.incoming_one)
  obtain ⟨e,g₃,g₄,ed,ee,he,ue⟩ :=
    Normalized.prepare r Q.hH Q.hI Q.norm.allowed Q.norm.incoming_one
  exact ⟨⟨h,r,rd,re,rh,b,e,bd,be,ed,ee,hb,he,ub,ue,⟨g₁,g₂⟩,⟨g₃,g₄⟩⟩, gc, gq⟩

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
