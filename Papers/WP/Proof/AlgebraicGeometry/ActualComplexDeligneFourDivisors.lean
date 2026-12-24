import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDiskFactor
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSeedOpen

/-! Keep the geometric witnesses for all four equations in a
neighbourhood of the fixed germ. Their ordering need not vary
continuously over the neighbourhood. -/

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

variable {K : Type} [Field K] [IsAlgClosed K] {T : Type} [TopologicalSpace T]

def Realized (G : StableMarkedCurveFamily S g n) (p : pt R ⟶ S)
    (v : ringOf (cartesianStableFamily G p)) (e : ℕ) (z : pt K ⟶ pt R) : Prop :=
  ∃ D : Divisor (cartesianStableFamily G (z ≫ p)) e, specialize G p z v = D.toCut.eqn

theorem realized_near {z : T → (pt K ⟶ pt R)} {a : T} (hz : ContinuousAtPoint z a)
    (P : PowerFrame G e k) (v : ringOf (cartesianStableFamily G p))
    (hv : v ∈ actualStablePowerPiece (cartesianStableFamily G p) e)
    (D : Divisor (cartesianStableFamily G (z a ≫ p)) e)
    (h : specialize G p (z a) v = D.toCut.eqn) :
    ∀ᶠ y in 𝓝 a, Realized (K := K) G p v e (z y) := by
  have hv' := of_raw (t := z a) (G := G) (p := p) v hv D h
  filter_upwards [near_divisor (p := p) hz P hv'] with y hy
  obtain ⟨M,hM⟩ := hy
  exact ⟨M,raw (G := G) (p := p) (t := z y) v hv hM⟩

variable {z : T → (pt K ⟶ pt R)} {w : T}

theorem four_from (hz : ContinuousAtPoint z w)
    (B : TripleFrame G)
    (L : Terms (cartesianStableFamily G p) k l)
    (H : Divisor (cartesianStableFamily G (z w ≫ p)) 3)
    (I : Divisor (cartesianStableFamily G (z w ≫ p)) 2)
    (M : Divisor (cartesianStableFamily G (z w ≫ p)) 3)
    (N : Divisor (cartesianStableFamily G (z w ≫ p)) 2)
    (c₁ : specialize G p (z w) L.c = H.toCut.eqn)
    (c₂ : specialize G p (z w) L.q = I.toCut.eqn)
    (c₃ : specialize G p (z w) L.h = M.toCut.eqn)
    (c₄ : specialize G p (z w) L.i = N.toCut.eqn) :
    ∀ᶠ y in 𝓝 w, Realized (K := K) G p L.c 3 (z y) ∧ Realized (K := K) G p L.q 2 (z y) ∧
      Realized (K := K) G p L.h 3 (z y) ∧ Realized (K := K) G p L.i 2 (z y) :=
  (realized_near hz B.three L.c L.hc H c₁).and
    ((realized_near hz B.two L.q L.hq I c₂).and
      ((realized_near hz B.three L.h L.hh M c₃).and
        (realized_near hz B.two L.i L.hi N c₄)))

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
