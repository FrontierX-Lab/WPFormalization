import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNearbyDivisors
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLengthFromFrames

/-! Lift one disjoint pair of pairs to a simultaneous moving symbol.
Only the four equations and the fixed power frames are used. -/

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

variable [IsAlgClosed K] [CharZero K] {k m : ℕ}
    (B : TripleFrame G) (A : High (cartesianStableFamily G p))
    (L : Terms (cartesianStableFamily G p) k m)

def presents (y : pt K ⟶ pt R) : Prop :=
  ∃ (s t : ℕ) (H : Cut (cartesianStableFamily G (y ≫ p)) 3 s)
    (I : Cut (cartesianStableFamily G (y ≫ p)) 2 t)
    (a : Data (B.read (y ≫ p)) k m),
    Good H ∧ Good I ∧ Apart H I ∧ Apart a.cubic a.quad ∧ a.Allowed H I ∧
      L.reads (specialize G p y) a H I

variable {C : Divisor (cartesianStableFamily G (z x ≫ p)) 3}
    {Q : Divisor (cartesianStableFamily G (z x ≫ p)) 2}
    {H : Divisor (cartesianStableFamily G (z x ≫ p)) 3}
    {I : Divisor (cartesianStableFamily G (z x ≫ p)) 2}

theorem forget_proof {U V : Type} (P : U → Prop) (σ : U → V) (u : U) (h : P u)
    (a : V) (e : σ ((⟨u, h⟩ : Subtype P).val) = a) : σ u = a := e

omit [CharZero K] in
theorem raw {a : ℕ} (v : ringOf (cartesianStableFamily G p))
    (hv : v ∈ actualStablePowerPiece (cartesianStableFamily G p) a)
    {t : pt K ⟶ pt R} {D : Divisor (cartesianStableFamily G (t ≫ p)) a}
    (h : records G p t ⟨v, hv⟩ D) :
    specialize G p t v = D.toCut.eqn := by
  exact forget_proof (fun u => u ∈ actualStablePowerPiece (cartesianStableFamily G p) a)
    (specialize G p t) v hv D.toCut.eqn h

theorem attach_proof {U V : Type} (P : U → Prop) (σ : U → V) (u : U) (h : P u)
    (a : V) (e : σ u = a) : σ ((⟨u, h⟩ : Subtype P).val) = a := e

omit [CharZero K] in
theorem of_raw {a : ℕ} (v : ringOf (cartesianStableFamily G p))
    (hv : v ∈ actualStablePowerPiece (cartesianStableFamily G p) a)
    {t : pt K ⟶ pt R} (D : Divisor (cartesianStableFamily G (t ≫ p)) a)
    (h : specialize G p t v = D.toCut.eqn) :
    records G p t ⟨v, hv⟩ D :=
  attach_proof (fun u => u ∈ actualStablePowerPiece (cartesianStableFamily G p) a)
    (specialize G p t) v hv D.toCut.eqn h

set_option maxHeartbeats 1200000 in
-- Intersect the four open loci and all six independent disjointness loci.
theorem near_symbol (hz : ContinuousAtPoint z x) (hr : 2 < 2 * g + n)
    (hk : B.dim₂ + k = A.d₅) (hm : B.dim₃ + m = A.d₅)
    (hc : records (d := 3) G p (z x) ⟨L.c, L.hc⟩ C)
    (hq : records (d := 2) G p (z x) ⟨L.q, L.hq⟩ Q)
    (hh : records (d := 3) G p (z x) ⟨L.h, L.hh⟩ H)
    (hi : records (d := 2) G p (z x) ⟨L.i, L.hi⟩ I)
    (cq : Apart C.toCut Q.toCut) (ht : Apart H.toCut I.toCut)
    (ch : Apart C.toCut H.toCut) (ci : Apart C.toCut I.toCut)
    (qh : Apart Q.toCut H.toCut) (qi : Apart Q.toCut I.toCut) :
    ∀ᶠ y in 𝓝 x, presents B L (z y) := by
  filter_upwards [near_divisor hz B.three hc, near_divisor hz B.two hq,
    near_divisor hz B.three hh, near_divisor hz B.two hi,
    near_apart hz hc hq cq, near_apart hz hh hi ht,
    near_apart hz hc hh ch, near_apart hz hc hi ci,
    near_apart hz hq hh qh, near_apart hz hq hi qi]
    with y hyc hyq hyh hyi hcq hhi hch hci hqh hqi
  obtain ⟨C',hc'⟩ := hyc
  obtain ⟨Q',hq'⟩ := hyq
  obtain ⟨H',hh'⟩ := hyh
  obtain ⟨I',hi'⟩ := hyi
  obtain ⟨a,_,_,ec,eq,main,cross⟩ :=
    same_length (B.read (z y ≫ p)) (fibreBasis G p (z y) A.five) hk hm C' Q' hr
  have he₁ := hhi H' I' hh' hi'
  have he₂ := main (hcq C' Q' hc' hq')
  have he₃ := cross (hch C' H' hc' hh') (hci C' I' hc' hi')
    (hqh Q' H' hq' hh') (hqi Q' I' hq' hi')
  refine ⟨_,_,H'.toCut,I'.toCut,a,H'.good hr (by decide),I'.good hr (by decide),
    he₁,he₂,he₃,?_⟩
  have rc := raw L.c L.hc hc'
  have rq := raw L.q L.hq hq'
  have rh := raw L.h L.hh hh'
  have ri := raw L.i L.hi hi'
  exact ⟨rc.trans ec.symm,rq.trans eq.symm,rh,ri⟩

end Vanishing

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
