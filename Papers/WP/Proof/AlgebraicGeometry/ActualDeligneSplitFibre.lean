import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalizedData

/-! On each fibre where the four equations cut out split divisors,
the polynomial quotient gives exactly the normalized determinant frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

open ComplexEtale

local notation:max "pt " K:max => Spec (CommRingCat.of K)

structure Resolved {Y : StableMarkedCurveFamily (pt ℂ) g n}
    (X : Triple Y) (k m : ℕ) (c : ℂ) where
  s : ℕ
  t : ℕ
  H : Cut Y 3 s
  I : Cut Y 2 t
  hH : Good H
  hI : Good I
  apart : Apart H I
  norm : UnitData X H I k m
  adjust : c = (norm.data.adjust : ℂ)

namespace Germ

variable {S : Scheme.{0}} {G : StableMarkedCurveFamily S g n}
    {π : S ⟶ pt ℂ} {X : TripleFrame G} {C : LocalChart π d} {x : Model d}
    (A : Germ R X C x)

def Splits (y : Model d) : Prop :=
  ∃ (s t : ℕ) (H : Cut (cartesianStableFamily G (A.point y ≫ A.p)) 3 s)
    (I : Cut (cartesianStableFamily G (A.point y ≫ A.p)) 2 t)
    (q : Data (X.read (A.point y ≫ A.p)) A.seed.pair.C.count A.seed.pair.Q.count),
    Good H ∧ Good I ∧ Apart H I ∧ Apart q.cubic q.quad ∧ q.Allowed H I ∧
      A.seed.terms.reads (specialize G A.p (A.point y)) q H I

theorem splits_centre (hr : 2 < 2 * g + n) : A.Splits x := by
  let b := A.seed.pair
  exact ⟨_,_,b.H.toCut,b.I.toCut,b.data,b.H.good hr (by decide),b.I.good hr (by decide),
    b.aux,b.main,b.cross,A.seed.reads⟩

theorem resolved {y : Model d} (hs : A.Splits y) (hn : A.den y ≠ 0)
    (he : A.point y ≫ A.p = C.point y) :
    Nonempty (Resolved (X.read (C.point y)) A.seed.pair.C.count A.seed.pair.Q.count
      (A.value y)) := by
  obtain ⟨s,t,H,I,q,hH,hI,hHI,hq,h,hr⟩ := hs
  obtain ⟨u,hu,hu'⟩ :=
    unit_data (X.read (A.point y ≫ A.p)) h.cubic h.quad hq h.cc h.cq h.qc h.qq
  have hv : A.seed.terms.reads (specialize G A.p (A.point y)) u.data H I :=
    ⟨hr.1.trans hu.symm,hr.2.1.trans hu'.symm,hr.2.2⟩
  have ha := A.spec u.allowed hv hn
  rw [u.incoming_one, mul_one] at ha
  rw [← he]
  exact ⟨⟨s,t,H,I,hH,hI,hHI,u,ha⟩⟩

end Germ

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
