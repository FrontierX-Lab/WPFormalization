import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGeometricWindows
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameSpecialization

/-! Use the projected point of the original chart in all four equations. -/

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

variable {R : Type} [CommRing R] {g n d : ℕ} {S : Scheme.{0}}
    {G : StableMarkedCurveFamily S g n} {π : S ⟶ ground}
    {B : TripleFrame G} {C : LocalChart π d} {x : Model d}
    (A : Symbol.Germ R B C x) (y : Model d) {w : ground ⟶ S}
    (hw : A.point y ≫ A.p = w)

def OriginalEquations {j l : ℕ} {c : ℂ} (Q : Resolved (B.read w) j l c) : Prop :=
  let L := A.seed.terms
  let h := specializeAt G A.p (A.point y) hw
  h L.c = Q.norm.data.cubic.eqn ∧ h L.q = Q.norm.data.quad.eqn ∧
    h L.h = Q.H.eqn ∧ h L.i = Q.I.eqn

theorem original_of_fits
    (Q : Resolved (B.read w) A.seed.pair.C.count A.seed.pair.Q.count (A.value y))
    (h : Fits A y Q) : OriginalEquations A y hw Q := by
  subst w
  obtain ⟨E,he,hr⟩ := h
  rw [eq_of_heq he]
  exact hr

end Evaluation

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
