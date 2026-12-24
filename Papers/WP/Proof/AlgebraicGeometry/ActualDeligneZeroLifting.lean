import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSupportApart

/-! On each nearby fibre the four degree-two and degree-three terms
define genuine split divisors. The open conditions use only their
closed zero schemes before the fibre is taken. -/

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

open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol Openness

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] {g n d e r : ℕ} {S : Scheme.{0}}
    (G : StableMarkedCurveFamily S g n) (p : pt R ⟶ S) (z : pt K ⟶ pt R)


variable (v : actualStablePowerPiece (cartesianStableFamily G p) d)
    (u : actualStablePowerPiece (cartesianStableFamily G p) e)


def records (D : Divisor (cartesianStableFamily G (z ≫ p)) d) : Prop :=
  specialize G p z v.val = D.toCut.eqn

theorem lift_good (C : Divisor (cartesianStableFamily G (z ≫ p)) d) (h : records G p z v C) :
    z (IsLocalRing.closedPoint K) ∈ Openness.good (projection (cartesianStableFamily G p) v) := by
  let w : actualStablePowerPiece (cartesianStableFamily G (z ≫ p)) d := ⟨C.toCut.eqn,C.toCut.grade⟩
  have he : C.toCut.eqn = w.val := rfl
  unfold records at h
  obtain ⟨i,hi⟩ := fibre_square G p z v w (h.trans he)
  have hh := finite_of_divisor (cartesianStableFamily G (z ≫ p)) w C he
  exact (good_iff hi).mpr hh

theorem realize (a : PowerFrame G d r)
    (h : z (IsLocalRing.closedPoint K) ∈ Openness.good (projection (cartesianStableFamily G p) v)) :
    ∃ C : Divisor (cartesianStableFamily G (z ≫ p)) d, records G p z v C := by
  have hspec := grade_specialization (F := (cartesianStableFamily G p))
    (G := (cartesianStableFamily G (z ≫ p)))
    (Spec.preimage z).hom (specialize G p z) (specialize_scalar G p z)
    (x := a.basis p) (y := a.basis (z ≫ p)) (specialize_low G p z a)
  let w : actualStablePowerPiece (cartesianStableFamily G (z ≫ p)) d :=
    ⟨specialize G p z v.val,hspec.1 v.val v.property⟩
  have he : specialize G p z v.val = w.val := rfl
  obtain ⟨i,hi⟩ := fibre_square G p z v w he
  obtain ⟨hf,hr⟩ := (good_iff hi).mp h
  exact ⟨divisor (cartesianStableFamily G (z ≫ p)) w,
    he.trans (divisor_eqn (cartesianStableFamily G (z ≫ p)) w).symm⟩

def apartOpen : Set (pt R) :=
  Openness.separate (cartesianStableFamily G p).prestable.projection
    (ideal (cartesianStableFamily G p) v) (ideal (cartesianStableFamily G p) u)

theorem apart_open : IsOpen (apartOpen G p v u) := by
  let _ := (cartesianStableFamily G p).prestable.proper
  exact isOpen_separate _ _ _

theorem apart_iff (C : Divisor (cartesianStableFamily G (z ≫ p)) d)
    (D : Divisor (cartesianStableFamily G (z ≫ p)) e)
    (hC : records G p z v C) (hD : records G p z u D) :
    z (IsLocalRing.closedPoint K) ∈ apartOpen G p v u ↔
      Disjoint (Set.range C.f) (Set.range D.f) := by
  let w : actualStablePowerPiece (cartesianStableFamily G (z ≫ p)) d := ⟨C.toCut.eqn,C.toCut.grade⟩
  let t : actualStablePowerPiece (cartesianStableFamily G (z ≫ p)) e := ⟨D.toCut.eqn,D.toCut.grade⟩
  have hw : C.toCut.eqn = w.val := rfl
  have ht : D.toCut.eqn = t.val := rfl
  unfold records at hC hD
  rw [apartOpen, separate_iff _ _ _ (point_square G p z) (ideal_specialize G p z v w (hC.trans hw))
    (ideal_specialize G p z u t (hD.trans ht)), support_eq C w hw, support_eq D t ht]

end Vanishing

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
