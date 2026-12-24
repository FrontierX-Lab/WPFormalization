import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSplitEquations

/-! A pointwise holomorphic coefficient, nonzero on a neighbourhood of every
centre in the original complex chart. It is determined by the four lifted
equations even if a different ordering of their zeros is used at each point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

open Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

open ComplexEtale
open WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {S : Scheme.{0}} {G : StableMarkedCurveFamily S g n}
    {π : S ⟶ pt ℂ} {X : TripleFrame G} {C : LocalChart π d} {x : Model d}

structure Germ (R : Type) [CommRing R] (X : TripleFrame G) (C : LocalChart π d) (x : Model d) where
  p : pt R ⟶ S
  open_map : IsOpenImmersion p
  high : High (cartesianStableFamily G p)
  point : Model d → Point (pt R)
  projects : ∀ᶠ y in 𝓝 x, point y ≫ p = C.point y
  regular : AnalyticPoints point x
  seed : Seed p X high (point x)

theorem exists_germ [IsAffine S] (X : TripleFrame G) (hr : 2 < 2 * g + n) (hx : x ∈ C.domain) :
    ∃ (R : Type) (_ : CommRing R), Nonempty (Germ R X C x) := by
  obtain ⟨R,hR,p,hp,z,hz,⟨B⟩⟩ := high_chart G π hr (C.point x)
  obtain ⟨a,ha⟩ := affine_lift p (C.analytic x hx) hz
  have he : a x ≫ p ≫ π = 𝟙 _ := by
    rw [← Category.assoc, ha.at_center, hz, C.ground_eq hx]
  obtain ⟨L⟩ := seed p X B (a x) hr π he
  exact ⟨R,hR,⟨⟨p,hp,B,a,ha.projects,ha.analytic,L⟩⟩⟩

namespace Germ

variable (A : Germ R X C x)

def num (y : Model d) := (Spec.preimage (A.point y)).hom (A.seed.terms.num A.p X A.high)
def den (y : Model d) := (Spec.preimage (A.point y)).hom (A.seed.terms.den A.p X A.high)
def value (y : Model d) := A.num y / A.den y

theorem spec {y : Model d}
    {q : Data (X.read (A.point y ≫ A.p)) A.seed.pair.C.count A.seed.pair.Q.count}
    {H : Cut (cartesianStableFamily G (A.point y ≫ A.p)) 3 l}
    {I : Cut (cartesianStableFamily G (A.point y ≫ A.p)) 2 b}
    (h : q.Allowed H I) (hr : A.seed.terms.reads (specialize G A.p (A.point y)) q H I)
    (hn : A.den y ≠ 0) :
    A.value y = ((q.adjust * incoming h : ℂˣ) : ℂ) :=
  (div_eq_iff hn).mpr (affine_fibre A.p X A.high (A.point y) A.seed.terms h hr).symm

theorem analytic : AnalyticAt ℂ A.value x :=
  (analytic_preimage A.regular (A.seed.terms.num A.p X A.high)).div
    (analytic_preimage A.regular (A.seed.terms.den A.p X A.high)) A.seed.nonzero

theorem nonzero : A.value x ≠ 0 := by
  rw [A.spec A.seed.pair.cross A.seed.reads A.seed.nonzero]
  exact Units.ne_zero _

theorem neighbourhood :
    ∀ᶠ y in 𝓝 x, A.point y ≫ A.p = C.point y ∧ A.den y ≠ 0 ∧
      AnalyticAt ℂ A.value y ∧ A.value y ≠ 0 := by
  have hn : AnalyticAt ℂ A.den x :=
    analytic_preimage A.regular (A.seed.terms.den A.p X A.high)
  exact A.projects.and ((hn.continuousAt.eventually_ne A.seed.nonzero).and
    (A.analytic.eventually_analyticAt.and (A.analytic.continuousAt.eventually_ne A.nonzero)))

end Germ

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
