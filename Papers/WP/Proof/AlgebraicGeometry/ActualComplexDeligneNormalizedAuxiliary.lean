import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNormalizedTransport

/-! The two normalized local choices and one new common auxiliary
divisor on the same marked curve, all with compatible lengths. -/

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

namespace Normalized

variable {g n k l u v d e : ℕ} {F G : StableMarkedCurveFamily ground g n}
    {x : Triple F} {y : Triple G} {p : Data x k l} {q : Data y k l}
    {D : Cut F 3 u} {E : Cut F 2 v}

variable {s t : ℕ}

theorem prepare (r : Data x s t) (hd : Good D) (he : Good E) (h : p.Allowed D E)
    (hn : incoming h = 1) :
    ∃ b : Data x s t, Good b.cubic ∧ Good b.quad ∧
      HEq b.cubic D ∧ HEq b.quad E ∧ ∃ hb : p.Allowed b.cubic b.quad, incoming hb = 1 := by
  obtain ⟨b,hb,hb'⟩ := columns x hd he
  obtain ⟨rfl,rfl⟩ := Split.counts b r (Iso.refl _)
  subst D E
  exact ⟨b,hd,he,HEq.rfl,HEq.rfl,h,hn⟩

variable {c w : ℂ}

structure Comparison (P : Resolved x k l c) (Q : Resolved y k l w) (a : F ≅ G) where
  h : Symbol.Comparison P.norm.data Q.norm.data a
  common : Data y h.u h.v
  commonD : common.cubic = h.D
  commonE : common.quad = h.E
  apart : Apart common.cubic common.quad
  first : Data y h.u h.v
  second : Data y h.u h.v
  firstD : HEq first.cubic (P.H.move a)
  firstE : HEq first.quad (P.I.move a)
  secondD : HEq second.cubic Q.H
  secondE : HEq second.quad Q.I
  allowed₁ : (P.norm.data.move a y h.cubic h.quad).Allowed first.cubic first.quad
  allowed₂ : Q.norm.data.Allowed second.cubic second.quad
  one₁ : incoming allowed₁ = 1
  one₂ : incoming allowed₂ = 1
  good₁ : Good first.cubic ∧ Good first.quad
  good₂ : Good second.cubic ∧ Good second.quad

theorem comparison (P : Resolved x k l c) (Q : Resolved y k l w) (a : F ≅ G)
    (hr : 2 < 2 * g + n) : Nonempty (Comparison P Q a) := by
  obtain ⟨h,r,rd,re,rh⟩ := Split.comparison P.norm.data Q.norm.data a hr
    P.norm.allowed.cubic P.norm.allowed.quad Q.norm.allowed.cubic Q.norm.allowed.quad
  obtain ⟨b,g₁,g₂,bd,be,hb,ub⟩ :=
    prepare r (P.hH.move a) (P.hI.move a) (allowed_move (y := y) a P.norm.allowed)
      ((incoming_move a P.norm.allowed).trans P.norm.incoming_one)
  obtain ⟨e,g₃,g₄,ed,ee,he,ue⟩ := prepare r Q.hH Q.hI Q.norm.allowed Q.norm.incoming_one
  exact ⟨⟨h,r,rd,re,rh,b,e,bd,be,ed,ee,hb,he,ub,ue,⟨g₁,g₂⟩,⟨g₃,g₄⟩⟩⟩

end Normalized

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
