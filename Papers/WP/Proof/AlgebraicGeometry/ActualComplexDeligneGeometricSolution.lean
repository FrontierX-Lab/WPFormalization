import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGermDivisors

/-! Normalization changes the evaluations while preserving the
four specialized equations and their simple geometric zeroes. -/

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

def GeometricSolution (F : StableMarkedCurveFamily ground g n) {X : Triple F} {c : ℂ}
    (P : Resolved X k l c) : Prop :=
  Geometric P.norm.data.cubic ∧ Geometric P.norm.data.quad ∧
    Geometric P.H ∧ Geometric P.I

def Fits (y : Model d) {F : StableMarkedCurveFamily ground g n} {X : Triple F}
    {c : ℂ} (P : Resolved X k l c) : Prop :=
  ∃ Q : Resolved (B.read (A.point y ≫ A.p)) A.seed.pair.C.count A.seed.pair.Q.count
      (A.value y), HEq P Q ∧
      A.seed.terms.reads (specialize G A.p (A.point y)) Q.norm.data Q.H Q.I

variable {K : Type} [Field K] [IsAlgClosed K] {z : pt K ⟶ pt R}
    {Y : StableMarkedCurveFamily (pt K) g n}

def GeometricOver (D : Cut Y e k) := ∃ B : Split.Divisor Y e, D.eqn = B.toCut.eqn

theorem realized_cut {D : Cut (cartesianStableFamily G (z ≫ p)) e k}
    {v : ringOf (cartesianStableFamily G p)} (h : Realized (K := K) G p v e z)
    (r : specialize G p z v = D.eqn) : GeometricOver (K := K) D := by
  obtain ⟨E,hE⟩ := h
  exact ⟨E,r.symm.trans hE⟩

theorem recorded_geometry {r s : ℕ} {T : Triple (cartesianStableFamily G (z ≫ p))}
    {L : Terms (cartesianStableFamily G p) k l}
    (h : Recorded (K := K) G p L z)
    (q : Data T k l) (H : Cut (cartesianStableFamily G (z ≫ p)) 3 r)
    (I : Cut (cartesianStableFamily G (z ≫ p)) 2 s)
    (hv : L.reads (specialize G p z) q H I) :
    GeometricOver (K := K) q.cubic ∧ GeometricOver (K := K) q.quad ∧
      GeometricOver (K := K) H ∧ GeometricOver (K := K) I :=
  ⟨realized_cut (D := q.cubic) h.1 hv.1, realized_cut (D := q.quad) h.2.1 hv.2.1,
    realized_cut (D := H) h.2.2.1 hv.2.2.1, realized_cut (D := I) h.2.2.2 hv.2.2.2⟩

theorem fitted {y : Model d} (hs : A.Splits y) (hf : Four A y)
    (hn : A.den y ≠ 0) (he : A.point y ≫ A.p = C.point y) :
    ∃ P : Resolved (B.read (C.point y)) A.seed.pair.C.count A.seed.pair.Q.count (A.value y),
      GeometricSolution _ P ∧ Fits A y P := by
  obtain ⟨s,t,H,I,q,hH,hI,hHI,hq,h,hr⟩ := hs
  obtain ⟨u,hu,hu'⟩ :=
    unit_data (B.read (A.point y ≫ A.p)) h.cubic h.quad hq h.cc h.cq h.qc h.qq
  have hv : A.seed.terms.reads (specialize G A.p (A.point y)) u.data H I :=
    ⟨hr.1.trans hu.symm,hr.2.1.trans hu'.symm,hr.2.2⟩
  have ha := A.spec u.allowed hv hn
  rw [u.incoming_one,mul_one] at ha
  rw [← he]
  let Q : Resolved (B.read (A.point y ≫ A.p)) A.seed.pair.C.count A.seed.pair.Q.count
      (A.value y) := ⟨s,t,H,I,hH,hI,hHI,u,ha⟩
  refine ⟨Q,?_,Q,HEq.rfl,hv⟩
  exact recorded_geometry (K := ℂ) hf u.data H I hv

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
