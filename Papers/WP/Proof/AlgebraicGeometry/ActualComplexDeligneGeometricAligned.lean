import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGeometricCommon
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDisplayOverlap

/-! All five quotients used in the three local comparison formulas have
simple zero and pole disks on the same target curve. -/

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

structure SimplePair (p : Data x k l) : Prop where
  goodC : Good p.cubic
  goodQ : Good p.quad
  apart : Apart p.cubic p.quad
  cubic : Geometric p.cubic
  quad : Geometric p.quad

theorem SimplePair.realized (h : GeometricSolution F P) : SimplePair P.norm.data :=
  ⟨P.norm.allowed.cubic, P.norm.allowed.quad, P.norm.apart, h.1, h.2.1⟩

theorem SimplePair.move (h : SimplePair p) (a : F ≅ G) (y : Triple G) :
    SimplePair (p.move a y h.goodC h.goodQ) :=
  ⟨h.goodC.move a, h.goodQ.move a, Normalized.apart_move a h.apart,
    h.cubic.move a, h.quad.move a⟩

theorem SimplePair.auxiliary (p : Data x k l) {D : Cut F 3 u} {E : Cut F 2 v}
    (hd : Good D) (he : Good E) (ha : Apart D E) (hD : Geometric D) (hE : Geometric E)
    (hc : HEq p.cubic D) (hq : HEq p.quad E) : SimplePair p := by
  obtain ⟨r,_,_⟩ := Normalized.columns x hd he
  obtain ⟨rfl,rfl⟩ := Split.counts p r (Iso.refl _)
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hq
  exact ⟨hd,he,ha,hD,hE⟩

structure Aligned (b : Normalized.Comparison P Q a) : Prop where
  first : SimplePair b.first
  second : SimplePair b.second
  common : SimplePair b.common
  transported : SimplePair b.transported
  target : SimplePair Q.norm.data

theorem aligned (a : F ≅ G) (hr : 2 < 2 * g + n)
    (hp : GeometricSolution F P) (hq : GeometricSolution G Q) :
    ∃ b : Normalized.Comparison P Q a, Aligned b := by
  obtain ⟨b,hc,hd⟩ := geometric_comparison P Q a hr
  refine ⟨b, ?_, ?_, ?_, (SimplePair.realized hp).move a y, SimplePair.realized hq⟩
  · exact SimplePair.auxiliary b.first (P.hH.move a) (P.hI.move a)
      (Normalized.apart_move a P.apart) (hp.2.2.1.move a) (hp.2.2.2.move a) b.firstD b.firstE
  · exact SimplePair.auxiliary b.second Q.hH Q.hI Q.apart hq.2.2.1 hq.2.2.2 b.secondD b.secondE
  · exact ⟨b.commonD.symm ▸ b.h.goodD,b.commonE.symm ▸ b.h.goodE,b.apart,hc,hd⟩

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
