import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNearbySymbols

/-! The seed supplied by the moving pencil construction remains
usable on an actual complex neighbourhood of its centre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {X Y Z : Scheme.{0}} {ι : Type}

namespace Vanishing

open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol Openness Filter
open scoped _root_.Topology

variable {R K : Type} [CommRing R] [Field K] {g n d e r : ℕ} {S : Scheme.{0}}
    {G : StableMarkedCurveFamily S g n} {p : pt R ⟶ S}
    {T : Type} [TopologicalSpace T] {x : T} {z : T → (pt K ⟶ pt R)}

open ComplexEtale

theorem via [IsAlgClosed K] [CharZero K] (hz : ContinuousAtPoint z x)
    (B : TripleFrame G) (A : High (cartesianStableFamily G p))
    (C : Divisor (cartesianStableFamily G (z x ≫ p)) 3)
    (Q : Divisor (cartesianStableFamily G (z x ≫ p)) 2)
    (H : Divisor (cartesianStableFamily G (z x ≫ p)) 3)
    (I : Divisor (cartesianStableFamily G (z x ≫ p)) 2)
    (a : Data (B.read (z x ≫ p)) C.count Q.count)
    (L : Terms (cartesianStableFamily G p) C.count Q.count)
    (ec : a.cubic = C.toCut) (eq : a.quad = Q.toCut)
    (main : Apart a.cubic a.quad) (aux : Apart H.toCut I.toCut) (h : a.Allowed H.toCut I.toCut)
    (reads : L.reads (specialize G p (z x)) a H.toCut I.toCut)
    (hr : 2 < 2 * g + n) : ∀ᶠ y in 𝓝 x, presents B L (z y) := by
  have hs := fifth (B.read (z x ≫ p)) (fibreBasis G p (z x) A.five) a.c5 a.q5
  have hc := of_raw L.c L.hc C (reads.1.trans (congrArg Cut.eqn ec))
  have hq := of_raw L.q L.hq Q (reads.2.1.trans (congrArg Cut.eqn eq))
  have hh := of_raw L.h L.hh H reads.2.2.1
  have hi := of_raw L.i L.hi I reads.2.2.2
  refine near_symbol B A L hz hr hs.1 hs.2 hc hq hh hi ?_ aux ?_ ?_ ?_ ?_
  · rw [← ec,← eq]
    exact main
  · rw [← ec]
    exact h.cc
  · rw [← ec]
    exact h.cq
  · rw [← eq]
    exact h.qc
  · rw [← eq]
    exact h.qq

theorem seed_open {z : T → Point (pt R)} (hz : ContinuousAtPoint (K := ℂ) z x)
    (B : TripleFrame G) (A : High (cartesianStableFamily G p))
    (L : Seed p B A (z x)) (hr : 2 < 2 * g + n) :
    ∀ᶠ y in 𝓝 x, presents (K := ℂ) B L.terms (z y) :=
  via hz B A L.pair.C L.pair.Q L.pair.H L.pair.I L.pair.data L.terms
    L.pair.cubic L.pair.quad L.pair.main L.pair.aux L.pair.cross L.reads hr

theorem split_open {π : S ⟶ pt ℂ} {B : TripleFrame G} {C : LocalChart π d}
    {w : Model d} (L : Germ R B C w) (hr : 2 < 2 * g + n) :
    ∀ᶠ y in 𝓝 w, L.Splits y := by
  have hz : ContinuousAtPoint (K := ℂ) L.point w := fun a ha =>
    (analytic_preimage L.regular a).continuousAt.eventually_ne ha
  exact seed_open hz B L.high L.seed hr

end Vanishing

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
