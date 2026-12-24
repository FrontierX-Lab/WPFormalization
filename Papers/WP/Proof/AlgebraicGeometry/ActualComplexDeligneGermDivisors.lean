import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFourDivisors

/-! The four equations on a single base chart continue to have
geometric split divisors on every sufficiently close fibre. -/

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

variable {R : Type} [CommRing R] {g n k l d e : ℕ} {S : Scheme.{0}}
    {G : StableMarkedCurveFamily S g n} {p : pt R ⟶ S}
    {π : S ⟶ ground} {B : TripleFrame G} {C : LocalChart π d}
    {x : Model d} (A : Symbol.Germ R B C x)

variable {K : Type} [Field K] [IsAlgClosed K] {T : Type} [TopologicalSpace T] {w : T}

def Recorded (G : StableMarkedCurveFamily S g n) (p : pt R ⟶ S)
    (L : Terms (cartesianStableFamily G p) k l) (z : pt K ⟶ pt R) : Prop :=
  Realized (K := K) G p L.c 3 z ∧ Realized (K := K) G p L.q 2 z ∧
    Realized (K := K) G p L.h 3 z ∧ Realized (K := K) G p L.i 2 z

theorem via_pair {z : T → (pt K ⟶ pt R)} (hz : ContinuousAtPoint z w)
    (B : TripleFrame G)
    (H : Divisor (cartesianStableFamily G (z w ≫ p)) 3)
    (I : Divisor (cartesianStableFamily G (z w ≫ p)) 2)
    (M : Divisor (cartesianStableFamily G (z w ≫ p)) 3)
    (N : Divisor (cartesianStableFamily G (z w ≫ p)) 2)
    (a : Data (B.read (z w ≫ p)) H.count I.count)
    (L : Terms (cartesianStableFamily G p) H.count I.count)
    (ec : a.cubic = H.toCut) (eq : a.quad = I.toCut)
    (reads : L.reads (specialize G p (z w)) a M.toCut N.toCut) :
    ∀ᶠ y in 𝓝 w, Recorded (K := K) G p L (z y) :=
  four_from hz B L H I M N (reads.1.trans (congrArg Cut.eqn ec))
    (reads.2.1.trans (congrArg Cut.eqn eq)) reads.2.2.1 reads.2.2.2

theorem via_seed {z : T → Point (pt R)} (hz : ContinuousAtPoint (K := ℂ) z w)
    (B : TripleFrame G) (H : High (cartesianStableFamily G p)) (L : Seed p B H (z w)) :
    ∀ᶠ y in 𝓝 w, Recorded (K := ℂ) G p L.terms (z y) :=
  via_pair hz B L.pair.C L.pair.Q L.pair.H L.pair.I L.pair.data L.terms
    L.pair.cubic L.pair.quad L.reads

def Four (y : Model d) : Prop :=
  Recorded (K := ℂ) G A.p A.seed.terms (A.point y)

theorem four_near : ∀ᶠ y in 𝓝 x, Four A y := by
  have hz : ContinuousAtPoint (K := ℂ) A.point x := fun a ha =>
    (analytic_preimage A.regular a).continuousAt.eventually_ne ha
  exact via_seed hz B A.high A.seed

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
